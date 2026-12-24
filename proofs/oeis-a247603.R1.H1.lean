import OMAReductions.R_oeis_a247603_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.NormNum.Prime
import Mathlib.NumberTheory.PrimeCounting
import Mathlib
import Mathlib.Tactic.FinCases

/-!
# Prime counts certifying the finite range of OEIS A247603

Zhi-Wei Sun posed the original conjecture. The OEIS table supplies the
witnesses, including Hiroaki Yamanouchi's terms for 31 through 42.
The reduction by eoin-or isolates this finite range. Krgrocon's proof
of A321727 supplies the weighted Legendre recurrence and the packed
sieve and rank arguments.

For each index, the factorization of its witness gives the sum of
divisors by multiplicativity. Counting set bits in sieve intervals
then gives 27 of the prime counts directly. For the six larger
arguments, Meissel's formula counts the integers left after sieving
and subtracts the surviving semiprimes. Each interval is checked in
the kernel, including its endpoints. The largest argument is
16,501,714,563, for which the count is 734,138,496.

For @follperson, OpenAI Codex (gpt-6.2-astra) verified the factorizations,
prime-prefix counts, and weighted sum certificates and assembled the
proof. OpenAI Codex (gpt-6.1-sol) adapted Meissel's formula and its
sieve computations and certified the semiprime corrections.
-/

section
namespace A247603Certificate

/-- Evaluate the represented integer and its proposed divisor sum at the same time. -/
def factorValues : List (ℕ × ℕ) → ℕ × ℕ
  | [] => (1, 1)
  | (p, e) :: tail =>
    let rest := factorValues tail
    (p ^ e * rest.1, (∑ i ∈ Finset.range (e + 1), p ^ i) * rest.2)

def listedPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 41, 43, 83, 89, 101, 103, 193, 241, 271, 307, 353, 421, 643, 701, 773, 1327, 1549, 1861, 2081, 3329, 13033, 42017, 292727, 645647]

theorem listed_prime {p : ℕ} (h : p ∈ listedPrimes) : p.Prime := by
  simp only [listedPrimes, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals norm_num1

/-- Certify the prime powers and the coprimality needed for multiplicativity. -/
def valid : List (ℕ × ℕ) → Bool
  | [] => true
  | (p, e) :: tail =>
    decide (p ∈ listedPrimes) && decide ((p ^ e).Coprime (factorValues tail).1) && valid tail

theorem sigma_of_valid (f : List (ℕ × ℕ)) (ok : valid f = true) :
    ArithmeticFunction.sigma 1 (factorValues f).1 = (factorValues f).2 := by
  induction f with
  | nil => simp [factorValues]
  | cons a tail ih =>
    obtain ⟨p, e⟩ := a
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at ok
    simp only [factorValues, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime ok.1.2,
      ArithmeticFunction.sigma_one_apply_prime_pow (listed_prime ok.1.1), ih ok.2]

/-- The 33 published witnesses, in increasing order of the parameter. -/
def witnesses : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (10, 202, [(2, 1), (101, 1)]),
  (11, 386, [(2, 1), (193, 1)]),
  (12, 30, [(2, 1), (3, 1), (5, 1)]),
  (13, 36, [(2, 2), (3, 2)]),
  (14, 174, [(2, 1), (3, 1), (29, 1)]),
  (15, 10745, [(5, 1), (7, 1), (307, 1)]),
  (16, 1684, [(2, 2), (421, 1)]),
  (17, 2804, [(2, 2), (701, 1)]),
  (18, 1616, [(2, 4), (101, 1)]),
  (19, 40006, [(2, 1), (83, 1), (241, 1)]),
  (20, 6764, [(2, 2), (19, 1), (89, 1)]),
  (21, 996, [(2, 2), (3, 1), (83, 1)]),
  (22, 5775, [(3, 1), (5, 2), (7, 1), (11, 1)]),
  (23, 8131355, [(5, 1), (17, 1), (271, 1), (353, 1)]),
  (24, 19974, [(2, 1), (3, 1), (3329, 1)]),
  (25, 11264, [(2, 10), (11, 1)]),
  (26, 4446, [(2, 1), (3, 2), (13, 1), (19, 1)]),
  (27, 27882, [(2, 1), (3, 2), (1549, 1)]),
  (28, 4848, [(2, 4), (3, 1), (101, 1)]),
  (29, 32466, [(2, 1), (3, 1), (7, 1), (773, 1)]),
  (30, 162712, [(2, 3), (11, 1), (43, 2)]),
  (31, 532313373, [(3, 1), (41, 1), (103, 1), (42017, 1)]),
  (32, 2341816, [(2, 3), (292727, 1)]),
  (33, 30864, [(2, 4), (3, 1), (643, 1)]),
  (34, 14544, [(2, 4), (3, 2), (101, 1)]),
  (35, 63696, [(2, 4), (3, 1), (1327, 1)]),
  (36, 2880, [(2, 6), (3, 2), (5, 1)]),
  (37, 390990, [(2, 1), (3, 1), (5, 1), (13033, 1)]),
  (38, 135200, [(2, 5), (5, 2), (13, 2)]),
  (39, 133992, [(2, 3), (3, 2), (1861, 1)]),
  (40, 1331840, [(2, 7), (5, 1), (2081, 1)]),
  (41, 11621646, [(2, 1), (3, 2), (645647, 1)]),
  (42, 117990, [(2, 1), (3, 3), (5, 1), (19, 1), (23, 1)])
]

set_option maxRecDepth 8192 in
/-- Each stored factorization reconstructs its witness and certifies its divisor sum. -/
theorem table_valid : witnesses.all (fun (_, m, fs) => valid fs && decide ((factorValues fs).1 = m)) = true := by decide +kernel

end A247603Certificate
end

section
namespace A247603Certificate

def entry (i : Fin 33) := witnesses[i.val]'(show i.val < witnesses.length from i.isLt)

theorem entry_shape (i : Fin 33) :
    (entry i).1 = i.val + 10 ∧ 0 < (entry i).2.1 := by
  have h : ∀ i : Fin 33, (entry i).1 = i.val + 10 ∧ 0 < (entry i).2.1 := by decide +kernel
  exact h i

theorem entry_sigma (i : Fin 33) :
    ArithmeticFunction.sigma 1 (entry i).2.1 = (factorValues (entry i).2.2).2 := by
  have mem : entry i ∈ witnesses := List.getElem_mem _
  have ok := List.all_eq_true.mp table_valid _ mem
  change (valid (entry i).2.2 && decide ((factorValues (entry i).2.2).1 = (entry i).2.1)) = true at ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  rw [← ok.2]
  exact sigma_of_valid _ ok.1

theorem finish
    (counts : ∀ i : Fin 33, Nat.primeCounting ((entry i).2.1 * (entry i).1) =
      (factorValues (entry i).2.2).2) : ∀ n : ℕ, 10 ≤ n → n ≤ 42 →
      ∃ m : ℕ, 0 < m ∧ Nat.primeCounting (m * n) = ArithmeticFunction.sigma 1 m := by
  intro n lo hi
  let i : Fin 33 := ⟨n-10, by omega⟩
  have h := entry_shape i
  have hn : (entry i).1 = n := h.1.trans (by change n-10+10=n; omega)
  exact ⟨(entry i).2.1, h.2, hn ▸ (counts i).trans (entry_sigma i).symm⟩

end A247603Certificate
end

section
/- Packed-sieve lemmas from the accepted OEIS A321727 proof. -/
/-! Packed Eratosthenes masks. A doubling step copies the old mask, so only
log₂(width/p)+O(1) shifts build the entire block of multiples of p. -/
namespace SunPrimePermutation

def stripe (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | t+1 => let old := stripe p t; old ||| (old <<< (p*2^t))

theorem stripe_bit (p t i : ℕ) :
    (stripe p t).testBit i = true ↔ ∃ k < 2^t, i = p*k := by
  induction t generalizing i with
  | zero =>
    simp only [stripe, Nat.testBit_one_eq_true_iff_self_eq_zero, pow_zero, Nat.lt_one_iff]
    simp
  | succ t ih =>
    simp only [stripe, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq, ih]
    rw [pow_succ]
    constructor
    · rintro (⟨k,hk,hi⟩ | ⟨hle,k,hk,hi⟩)
      · exact ⟨k, by omega, hi⟩
      · refine ⟨2^t+k, by omega, ?_⟩
        rw [Nat.mul_add]
        omega
    · rintro ⟨k,hk,rfl⟩
      by_cases hsmall : k < 2^t
      · exact Or.inl ⟨k, hsmall, rfl⟩
      · right
        have hle : 2^t ≤ k := Nat.le_of_not_gt hsmall
        exact ⟨Nat.mul_le_mul_left p hle, k-2^t, by omega, (Nat.mul_sub p k (2^t)).symm⟩

def divMask (start p width : ℕ) : ℕ :=
  let offset := start % p
  let depth := ((width+offset)/p).log2+1
  ((stripe p depth) >>> offset) % 2^width

theorem divMask_bit (start p width j : ℕ) (_hp : 0 < p) (hj : j < width) :
    (divMask start p width).testBit j = true ↔ p ∣ start+j := by
  let offset := start % p
  let n := (width+offset)/p
  have hn : n < 2^(n.log2+1) := by
    by_cases h0 : n = 0
    · simp [h0]
    · exact (Nat.log2_lt h0).mp (by omega)
  have modEq : (offset+j) % p = (start+j) % p := by
    dsimp [offset]
    rw [Nat.add_mod, Nat.mod_mod]
    exact (Nat.add_mod start j p).symm
  unfold divMask
  simp only [Nat.testBit_mod_two_pow, hj, decide_true, Bool.true_and, Nat.testBit_shiftRight,
    stripe_bit]
  change (∃ k < 2^(n.log2+1), offset+j = p*k) ↔ p ∣ start+j
  constructor
  · rintro ⟨k, _, he⟩
    apply Nat.dvd_of_mod_eq_zero
    rw [← modEq, he]
    simp
  · intro h
    have hd : p ∣ offset+j := Nat.dvd_of_mod_eq_zero (modEq.trans (Nat.mod_eq_zero_of_dvd h))
    refine ⟨(offset+j)/p, ?_, (Nat.mul_div_cancel' hd).symm⟩
    exact lt_of_le_of_lt (Nat.div_le_div_right (by omega : offset+j ≤ width+offset)) hn

def blockedMask (start width : ℕ) : List ℕ → ℕ
  | [] => 0
  | p :: rest => divMask start p width ||| blockedMask start width rest

theorem blockedMask_bit (start width j : ℕ) (hj : j < width) (ds : List ℕ)
    (hds : ∀ p ∈ ds, 0 < p) :
    (blockedMask start width ds).testBit j = true ↔ ∃ p ∈ ds, p ∣ start+j := by
  induction ds with
  | nil => simp [blockedMask]
  | cons p rest ih =>
    simp only [blockedMask, Nat.testBit_or, Bool.or_eq_true]
    rw [divMask_bit _ _ _ _ (hds _ (.head _)) hj, ih (fun q h => hds q (.tail _ h))]
    simp

def roughMask (start width : ℕ) (ds : List ℕ) : ℕ :=
  (2^width-1) ^^^ blockedMask start width ds

theorem roughMask_bit (start width j : ℕ) (hj : j < width) (ds : List ℕ)
    (hds : ∀ p ∈ ds, 0 < p) :
    (roughMask start width ds).testBit j = true ↔ ∀ p ∈ ds, ¬p ∣ start+j := by
  have h := blockedMask_bit start width j hj ds hds
  simp only [roughMask, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, hj, decide_true]
  cases he : (blockedMask start width ds).testBit j <;> simp_all

end SunPrimePermutation


namespace SunPrimeNumeric
open Finset

/-- One bit every 16 places, for 2^t successive lanes. -/
abbrev spaced := SunPrimePermutation.stripe 16

theorem test_spaced (t i : ℕ) :
    (spaced t).testBit i = true ↔ i%16=0 ∧ i<16*2^t := by
  rw [SunPrimePermutation.stripe_bit]
  constructor
  · rintro ⟨k,hk,rfl⟩
    exact ⟨by simp,by omega⟩
  · rintro ⟨hm,hi⟩
    exact ⟨i/16,by omega,by omega⟩

def lane (t n j : ℕ) := (n >>> j) &&& spaced t

def selected (t n j : ℕ) : Finset ℕ :=
  (range (2^t)).filter (fun i => n.testBit (16*i+j))

theorem indices_lane (t n j : ℕ) : (lane t n j).bitIndices.toFinset =
    (selected t n j).image (fun i => 16*i) := by
  ext i
  simp only [List.mem_toFinset,Nat.mem_bitIndices,lane,Nat.testBit_and,
    Bool.and_eq_true,Nat.testBit_shiftRight,test_spaced,Finset.mem_image,
    selected,Finset.mem_filter,Finset.mem_range]
  constructor
  · rintro ⟨hh,hm,hl⟩
    have he : 16*(i/16)=i := by omega
    exact ⟨i/16,⟨by omega,by simpa [he,Nat.add_comm] using hh⟩,he⟩
  · rintro ⟨k,⟨hk,hm⟩,rfl⟩
    exact ⟨by simpa [Nat.add_comm] using hm,by simp,by omega⟩

private theorem residue_length (xs : List ℕ) (h : ∀ i∈xs,16∣i) :
    (xs.map (fun i => 2^i)).sum ≡ xs.length [MOD 65535] := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨k,hk⟩ := h a (by simp)
    have hz : 2^a ≡ 1 [MOD 65535] := by
      rw [hk,pow_mul]
      simpa using (show 2^16 ≡ 1 [MOD 65535] by decide).pow k
    simpa [Nat.add_comm] using hz.add (ih (fun i hi=>h i (by simp [hi])))

def countLane (t n j : ℕ) := lane t n j % 65535

theorem countLane_eq (t n j : ℕ) (ht : 2^t<65535) :
    countLane t n j=(selected t n j).card := by
  let b := lane t n j
  have he := indices_lane t n j
  have hi : ∀ i∈b.bitIndices,16∣i := by
    intro i h
    have hm : i∈(lane t n j).bitIndices.toFinset := List.mem_toFinset.mpr h
    rw [he] at hm
    obtain ⟨k,hk,he⟩:=Finset.mem_image.mp hm
    exact ⟨k,he.symm⟩
  have hc : b.bitIndices.length = (selected t n j).card := by
    rw [← List.toFinset_card_of_nodup b.bitIndices_nodup,he,Finset.card_image_of_injective]
    intro x y h; change 16*x=16*y at h; omega
  have hs : (selected t n j).card≤2^t := by
    simpa [selected] using Finset.card_le_card (Finset.filter_subset _ (range (2^t)))
  have hh := residue_length b.bitIndices hi
  rw [Nat.sum_map_two_pow_bitIndices,hc] at hh
  change b % 65535 = (selected t n j).card % 65535 at hh
  exact Eq.trans hh (Nat.mod_eq_of_lt (lt_of_le_of_lt hs ht))

def wordCount (t n : ℕ) : ℕ := ∑ j ∈ range 16, countLane t n j

theorem wordCount_eq (t n : ℕ) (ht : 2^t<65535) :
    wordCount t n = ((range (16*2^t)).filter (fun i => n.testBit i)).card := by
  let s := (range (16*2^t)).filter (fun i => n.testBit i)
  change _ = s.card
  rw [Finset.card_eq_sum_card_fiberwise (t:=range 16) (f:=fun i : ℕ=>i%16)
    (fun i _=>mem_range.mpr (Nat.mod_lt _ (by decide)))]
  unfold wordCount
  apply sum_congr rfl; intro j hj
  have hj' : j<16:=mem_range.mp hj
  rw [countLane_eq _ _ _ ht]
  apply Finset.card_bij (fun i _=>16*i+j)
  · intro i hi
    obtain ⟨hk,hh⟩ := Finset.mem_filter.mp hi
    have hk' := mem_range.mp hk
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_filter.mpr ⟨mem_range.mpr (by omega),hh⟩,by omega⟩
  · intro a ha b hb hab
    omega
  · intro i hi
    obtain ⟨hb,hm⟩:=Finset.mem_filter.mp hi
    obtain ⟨hlim,hh⟩:=Finset.mem_filter.mp hb
    have he := mem_range.mp hlim
    have eq : 16*(i/16)+j=i := by omega
    exact ⟨i/16,Finset.mem_filter.mpr ⟨mem_range.mpr (by omega),by rwa [eq]⟩,eq⟩

open SunPrimePermutation

theorem roughMask_prime_iff {ds : List ℕ} {d start w j : ℕ}
    (hds : ∀ p : ℕ, p ∈ ds ↔ p.Prime ∧ p ≤ d)
    (hstart : 1 < start) (hcut : d < start) (hmax : start+w ≤ (d+1)^2) (hj : j < w) :
    (roughMask start w ds).testBit j = true ↔ (start+j).Prime := by
  rw [roughMask_bit _ _ _ hj ds (fun p hp => ((hds p).mp hp).1.pos)]
  constructor
  · intro h
    by_contra hn
    have pm := Nat.minFac_prime (show start+j ≠ 1 by omega)
    have hsq := Nat.minFac_sq_le_self (by omega : 0 < start+j) hn
    have hle : (start+j).minFac ≤ d := by
      by_contra! hu
      have he := Nat.pow_le_pow_left (show d+1 ≤ (start+j).minFac by omega) 2
      omega
    exact h _ ((hds _).mpr ⟨pm,hle⟩) (Nat.minFac_dvd _)
  · intro hp q hq hh
    rcases hp.eq_one_or_self_of_dvd q hh with he|he
    · exact ((hds q).mp hq).1.ne_one he
    · have hd := ((hds q).mp hq).2
      omega

theorem primeCounting_sub_eq_wordCount {t start mask k : ℕ} (hs : 0 < start)
    (hk : k ≤ 16*2^t) (ht : 2^t < 65535)
    (hm : ∀ j < k, mask.testBit j = true ↔ (start+j).Prime) :
    Nat.primeCounting (start+k-1) - Nat.primeCounting (start-1) = wordCount t (mask%2^k) := by
  rw [wordCount_eq _ _ ht]
  have he : (range (16*2^t)).filter (fun j => (mask%2^k).testBit j) =
      (range k).filter (fun j => (start+j).Prime) := by
    ext j
    simp only [mem_filter,mem_range,Nat.testBit_mod_two_pow,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨fun h => ⟨h.2.1,(hm _ h.2.1).mp h.2.2⟩,
      fun h => ⟨h.1.trans_le hk,h.1,(hm _ h.1).mpr h.2⟩⟩
  rw [he,← Nat.primesLE_card_eq_primeCounting,← Nat.primesLE_card_eq_primeCounting]
  simp only [Nat.primesLE_eq_filter_range,Finset.card_filter]
  rw [show start+k-1+1 = start+k by omega,show start-1+1 = start by omega,Finset.sum_range_add]
  omega

end SunPrimeNumeric
end

section
namespace OrdinaryPrefix
open SunPrimePermutation SunPrimeNumeric

def ds2700 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699]

private def smallPrimeTest (p : ℕ) : Bool :=
  if p≤52 then decide p.Prime else p≤2700 && p.gcd (Nat.factorial 52)==1

private theorem smallPrimeTest_iff (p : ℕ) :
    smallPrimeTest p=true ↔ p.Prime ∧ p≤2700 := by
  unfold smallPrimeTest
  split_ifs with h
  · simp [show p≤2700 by omega]
  · simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
    constructor
    · rintro ⟨hb,hg⟩
      refine ⟨?_,hb⟩
      by_contra hn
      have hp := Nat.minFac_prime (show p≠1 by omega)
      have hq := Nat.minFac_sq_le_self (show p>0 by omega) hn
      have hd : p.minFac≤52 := by
        by_contra! hf
        have := Nat.pow_le_pow_left (show 53≤p.minFac by omega) 2
        omega
      have := Nat.dvd_gcd (Nat.minFac_dvd p) (Nat.dvd_factorial hp.pos hd)
      exact hp.not_dvd_one (hg ▸ this)
    · rintro ⟨hp,hb⟩
      refine ⟨hb,hp.coprime_iff_not_dvd.mpr ?_⟩
      exact fun hd=>h ((hp.dvd_factorial).mp hd)

private theorem ds_checked : (List.range 2701).filter smallPrimeTest = ds2700 := by
  set_option maxRecDepth 100000 in
  set_option maxHeartbeats 0 in
    decide +kernel

theorem ds2700_correct (p : ℕ) : p∈ds2700 ↔ p.Prime ∧ p≤2700 := by
  rw [← ds_checked,List.mem_filter,List.mem_range,smallPrimeTest_iff]
  exact ⟨fun h=>h.2, fun h=>⟨by omega,h⟩⟩

def width : ℕ := 262144
def edge (i : ℕ) : ℕ := 4096 + width * i
def primeMask (i : ℕ) : ℕ := roughMask (edge i + 1) width ds2700

theorem rank_at {i k : ℕ} (hi : i < 27) (hk : k ≤ width) :
    Nat.primeCounting (edge i + k) =
      Nat.primeCounting (edge i) + wordCount 14 (primeMask i % 2^k) := by
  have hm : ∀ j < k, (primeMask i).testBit j = true ↔ (edge i + 1 + j).Prime := by
    intro j hj
    apply roughMask_prime_iff ds2700_correct
    · unfold edge; omega
    · unfold edge; omega
    · unfold edge width; omega
    · omega
  have d := primeCounting_sub_eq_wordCount (t := 14) (start := edge i + 1)
    (by omega) hk (by decide) hm
  have m := Nat.monotone_primeCounting (Nat.le_add_right (edge i) k)
  rw [show edge i + 1 + k - 1 = edge i + k by omega, Nat.add_sub_cancel] at d
  omega

def firstDivisors := ds2700.filter (fun p => p ≤ 64)
def firstMask := roughMask 65 4096 firstDivisors

theorem first_correct (v : ℕ) (lo : 64 ≤ v) (hi : v ≤ 4096) :
    Nat.primeCounting v = 18 + wordCount 8 (firstMask % 2^(v-64)) := by
  have hd : ∀ p, p ∈ firstDivisors ↔ p.Prime ∧ p ≤ 64 := by
    intro p
    simp only [firstDivisors,List.mem_filter,ds2700_correct,decide_eq_true_eq]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans (by decide)⟩, h.2⟩⟩
  have hm : ∀ j < v - 64, firstMask.testBit j = true ↔ (65 + j).Prime := by
    intro j hj
    apply roughMask_prime_iff hd (by decide) (by decide) (by decide)
    omega
  have d := primeCounting_sub_eq_wordCount (t := 8) (start := 65)
    (by decide) (by change v-64 ≤ 4096; omega) (by decide) hm
  have m := Nat.monotone_primeCounting lo
  have base : Nat.primeCounting 64 = 18 := by decide
  rw [show 65 + (v - 64) - 1 = v by omega] at d
  change Nat.primeCounting v - Nat.primeCounting 64 = _ at d
  omega

def initial (v : ℕ) := if v < 64 then Nat.primeCounting v
  else 18 + wordCount 8 (firstMask % 2^(v-64))

theorem initial_correct {v : ℕ} (hv : v ≤ 4096) : initial v = Nat.primeCounting v := by
  unfold initial
  split_ifs with h
  · rfl
  · exact (first_correct v (by omega) hv).symm

/-- Counts at complete block boundaries, accumulated from independently checked masks. -/
def bases : ℕ → ℕ
  | 0 => initial 4096
  | i+1 => bases i + wordCount 14 (primeMask i % 2^width)

theorem bases_correct (i : ℕ) (hi : i ≤ 27) : bases i = Nat.primeCounting (edge i) := by
  induction i with
  | zero => exact initial_correct (le_refl _)
  | succ i ih =>
    rw [bases, ih (by omega)]
    rw [show edge (i+1) = edge i + width by simp [edge,Nat.mul_succ,Nat.add_assoc]]
    exact (rank_at (i := i) (k := width) (by omega) (le_refl _)).symm

def boundaries : List ℕ := [564, 23332, 43703, 63247, 82314, 101066, 119553, 137778, 155899, 173795, 191590, 209288, 226820, 244359, 261655, 278997, 296212, 313359, 330447, 347519, 364472, 381393, 398161, 415022, 431772, 448434, 465148, 481869]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
/-- Every tabulated count follows from the primality masks for the preceding blocks. -/
def boundaries_checked : ∀ i : Fin 28, boundaries[i.val]! = bases i.val := by
  decide +kernel

def countAt (v : ℕ) : ℕ :=
  if v ≤ 4096 then initial v else
    let i := (v - 4097) / width
    boundaries[i]! + wordCount 14 (primeMask i % 2^(v - edge i))

theorem countAt_eq {v : ℕ} (hv : v ≤ 7000000) : countAt v = Nat.primeCounting v := by
  unfold countAt
  split_ifs with h
  · exact initial_correct h
  · let i := (v - 4097) / width
    have hi : i < 27 := by dsimp [i,width]; omega
    have h1 : edge i ≤ v := by dsimp [i,edge,width]; omega
    have h2 : v-edge i ≤ width := by dsimp [i,edge,width]; omega
    change boundaries[i]! + _ = _
    rw [boundaries_checked ⟨i, by omega⟩, bases_correct i (by omega), ← rank_at hi h2, Nat.add_sub_of_le h1]

end OrdinaryPrefix
end

section
namespace A247603Certificate

set_option maxRecDepth 8192 in
def pi_10 : Nat.primeCounting 2020 = 306 :=
  (OrdinaryPrefix.countAt_eq (by decide)).symm.trans (by decide +kernel)

set_option maxRecDepth 8192 in
def pi_11 : Nat.primeCounting 4246 = 582 :=
  (OrdinaryPrefix.countAt_eq (by decide)).symm.trans (by decide +kernel)

set_option maxRecDepth 8192 in
def pi_12 : Nat.primeCounting 360 = 72 :=
  (OrdinaryPrefix.countAt_eq (by decide)).symm.trans (by decide +kernel)

set_option maxRecDepth 8192 in
def pi_13 : Nat.primeCounting 468 = 91 :=
  (OrdinaryPrefix.countAt_eq (by decide)).symm.trans (by decide +kernel)

set_option maxRecDepth 8192 in
def pi_14 : Nat.primeCounting 2436 = 360 :=
  (OrdinaryPrefix.countAt_eq (by decide)).symm.trans (by decide +kernel)

set_option maxRecDepth 8192 in
def pi_15 : Nat.primeCounting 161175 = 14784 :=
  (OrdinaryPrefix.countAt_eq (by decide)).symm.trans (by decide +kernel)

set_option maxRecDepth 8192 in
def pi_16 : Nat.primeCounting 26944 = 2954 :=
  (OrdinaryPrefix.countAt_eq (by decide)).symm.trans (by decide +kernel)

set_option maxRecDepth 8192 in
def pi_17 : Nat.primeCounting 47668 = 4914 :=
  (OrdinaryPrefix.countAt_eq (by decide)).symm.trans (by decide +kernel)

set_option maxRecDepth 8192 in
def pi_18 : Nat.primeCounting 29088 = 3162 :=
  (OrdinaryPrefix.countAt_eq (by decide)).symm.trans (by decide +kernel)

set_option maxRecDepth 8192 in
def pi_19 : Nat.primeCounting 760114 = 60984 :=
  (OrdinaryPrefix.countAt_eq (by decide)).symm.trans (by decide +kernel)

set_option maxRecDepth 8192 in
def pi_20 : Nat.primeCounting 135280 = 12600 :=
  (OrdinaryPrefix.countAt_eq (by decide)).symm.trans (by decide +kernel)

set_option maxRecDepth 8192 in
def pi_21 : Nat.primeCounting 20916 = 2352 :=
  (OrdinaryPrefix.countAt_eq (by decide)).symm.trans (by decide +kernel)

set_option maxRecDepth 8192 in
def pi_22 : Nat.primeCounting 127050 = 11904 :=
  (OrdinaryPrefix.countAt_eq (by decide)).symm.trans (by decide +kernel)

set_option maxRecDepth 8192 in
def pi_24 : Nat.primeCounting 479376 = 39960 :=
  (OrdinaryPrefix.countAt_eq (by decide)).symm.trans (by decide +kernel)

set_option maxRecDepth 8192 in
def pi_25 : Nat.primeCounting 281600 = 24564 :=
  (OrdinaryPrefix.countAt_eq (by decide)).symm.trans (by decide +kernel)

set_option maxRecDepth 8192 in
def pi_26 : Nat.primeCounting 115596 = 10920 :=
  (OrdinaryPrefix.countAt_eq (by decide)).symm.trans (by decide +kernel)

set_option maxRecDepth 8192 in
def pi_27 : Nat.primeCounting 752814 = 60450 :=
  (OrdinaryPrefix.countAt_eq (by decide)).symm.trans (by decide +kernel)

set_option maxRecDepth 8192 in
def pi_28 : Nat.primeCounting 135744 = 12648 :=
  (OrdinaryPrefix.countAt_eq (by decide)).symm.trans (by decide +kernel)

set_option maxRecDepth 8192 in
def pi_29 : Nat.primeCounting 941514 = 74304 :=
  (OrdinaryPrefix.countAt_eq (by decide)).symm.trans (by decide +kernel)

set_option maxRecDepth 8192 in
def pi_30 : Nat.primeCounting 4881360 = 340740 :=
  (OrdinaryPrefix.countAt_eq (by decide)).symm.trans (by decide +kernel)

set_option maxRecDepth 8192 in
def pi_33 : Nat.primeCounting 1018512 = 79856 :=
  (OrdinaryPrefix.countAt_eq (by decide)).symm.trans (by decide +kernel)

set_option maxRecDepth 8192 in
def pi_34 : Nat.primeCounting 494496 = 41106 :=
  (OrdinaryPrefix.countAt_eq (by decide)).symm.trans (by decide +kernel)

set_option maxRecDepth 8192 in
def pi_35 : Nat.primeCounting 2229360 = 164672 :=
  (OrdinaryPrefix.countAt_eq (by decide)).symm.trans (by decide +kernel)

set_option maxRecDepth 8192 in
def pi_36 : Nat.primeCounting 103680 = 9906 :=
  (OrdinaryPrefix.countAt_eq (by decide)).symm.trans (by decide +kernel)

set_option maxRecDepth 8192 in
def pi_38 : Nat.primeCounting 5137600 = 357399 :=
  (OrdinaryPrefix.countAt_eq (by decide)).symm.trans (by decide +kernel)

set_option maxRecDepth 8192 in
def pi_39 : Nat.primeCounting 5225688 = 363090 :=
  (OrdinaryPrefix.countAt_eq (by decide)).symm.trans (by decide +kernel)

set_option maxRecDepth 8192 in
def pi_42 : Nat.primeCounting 4955580 = 345600 :=
  (OrdinaryPrefix.countAt_eq (by decide)).symm.trans (by decide +kernel)

end A247603Certificate
end

section
namespace A247603Certificate

theorem finish_six
    (pi_23 : Nat.primeCounting 187021165 = 10399104)
    (pi_31 : Nat.primeCounting 16501714563 = 734138496)
    (pi_32 : Nat.primeCounting 74938112 = 4390920)
    (pi_37 : Nat.primeCounting 14466630 = 938448)
    (pi_40 : Nat.primeCounting 53273600 = 3185460)
    (pi_41 : Nat.primeCounting 476487486 = 25180272)
    : ∀ n : ℕ, 10 ≤ n → n ≤ 42 → ∃ m : ℕ, 0 < m ∧
      Nat.primeCounting (m * n) = ArithmeticFunction.sigma 1 m := by
  apply finish
  intro i
  fin_cases i
  · change Nat.primeCounting 2020 = 306
    exact pi_10
  · change Nat.primeCounting 4246 = 582
    exact pi_11
  · change Nat.primeCounting 360 = 72
    exact pi_12
  · change Nat.primeCounting 468 = 91
    exact pi_13
  · change Nat.primeCounting 2436 = 360
    exact pi_14
  · change Nat.primeCounting 161175 = 14784
    exact pi_15
  · change Nat.primeCounting 26944 = 2954
    exact pi_16
  · change Nat.primeCounting 47668 = 4914
    exact pi_17
  · change Nat.primeCounting 29088 = 3162
    exact pi_18
  · change Nat.primeCounting 760114 = 60984
    exact pi_19
  · change Nat.primeCounting 135280 = 12600
    exact pi_20
  · change Nat.primeCounting 20916 = 2352
    exact pi_21
  · change Nat.primeCounting 127050 = 11904
    exact pi_22
  · change Nat.primeCounting 187021165 = 10399104
    exact pi_23
  · change Nat.primeCounting 479376 = 39960
    exact pi_24
  · change Nat.primeCounting 281600 = 24564
    exact pi_25
  · change Nat.primeCounting 115596 = 10920
    exact pi_26
  · change Nat.primeCounting 752814 = 60450
    exact pi_27
  · change Nat.primeCounting 135744 = 12648
    exact pi_28
  · change Nat.primeCounting 941514 = 74304
    exact pi_29
  · change Nat.primeCounting 4881360 = 340740
    exact pi_30
  · change Nat.primeCounting 16501714563 = 734138496
    exact pi_31
  · change Nat.primeCounting 74938112 = 4390920
    exact pi_32
  · change Nat.primeCounting 1018512 = 79856
    exact pi_33
  · change Nat.primeCounting 494496 = 41106
    exact pi_34
  · change Nat.primeCounting 2229360 = 164672
    exact pi_35
  · change Nat.primeCounting 103680 = 9906
    exact pi_36
  · change Nat.primeCounting 14466630 = 938448
    exact pi_37
  · change Nat.primeCounting 5137600 = 357399
    exact pi_38
  · change Nat.primeCounting 5225688 = 363090
    exact pi_39
  · change Nat.primeCounting 53273600 = 3185460
    exact pi_40
  · change Nat.primeCounting 476487486 = 25180272
    exact pi_41
  · change Nat.primeCounting 4955580 = 345600
    exact pi_42

end A247603Certificate
end

section
/-! Ordinary Legendre sieve, adapted from the general weighted sieve in
`proofs/oeis-a321727.lean`, namespace SunPrimePermutation. The reusable proof
architecture is by @Krgrocon, PR #27125; numerical data is generated separately. -/
namespace OrdinaryPrimeCount
open Finset

def roughNumbers (d x : ℕ) : Finset ℕ :=
  (Icc 1 x).filter (fun n => d.Coprime n)

def roughSum (w : ℕ → ℤ) (d x : ℕ) : ℤ := ∑ n ∈ roughNumbers d x, w n

theorem rough_split (w : ℕ → ℤ) (hmul : ∀ a b, w (a*b) = w a * w b)
    {p d : ℕ} (hp : p.Prime) (hd : d.Coprime p) (x : ℕ) :
    roughSum w (d*p) x = roughSum w d x - w p * roughSum w d (x/p) := by
  classical
  let S := roughNumbers d x
  have same : S.filter (fun n => ¬ p ∣ n) = roughNumbers (d*p) x := by
    ext n
    simp [S, roughNumbers, Nat.coprime_mul_iff_left, hp.coprime_iff_not_dvd, and_assoc]
  have removed : S.filter (fun n => p ∣ n) =
      (roughNumbers d (x/p)).image (fun n => p*n) := by
    ext n
    constructor
    · intro hn
      obtain ⟨hnS, ⟨k, rfl⟩⟩ := mem_filter.mp hn
      obtain ⟨hb, hcop⟩ := mem_filter.mp hnS
      obtain ⟨hl, hu⟩ := mem_Icc.mp hb
      apply mem_image.mpr
      refine ⟨k, mem_filter.mpr ⟨mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩, rfl⟩
      · cases k <;> simp_all
      · exact (Nat.le_div_iff_mul_le hp.pos).mpr (by simpa [Nat.mul_comm] using hu)
      · exact (Nat.coprime_mul_iff_right.mp hcop).2
    · intro hn
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hn
      obtain ⟨hb, hcop⟩ := mem_filter.mp hk
      obtain ⟨hl, hu⟩ := mem_Icc.mp hb
      apply mem_filter.mpr
      refine ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨?_, ?_⟩,
        Nat.coprime_mul_iff_right.mpr ⟨hd, hcop⟩⟩, dvd_mul_right _ _⟩
      · exact Nat.mul_pos hp.pos hl
      · simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hp.pos).mp hu
  have parts := Finset.sum_filter_add_sum_filter_not S (fun n => p ∣ n) w
  rw [same, removed, Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hp.pos h)] at parts
  simp only [hmul, ← Finset.mul_sum] at parts
  change roughSum w (d*p) x = roughSum w d x - w p * roughSum w d (x/p)
  unfold roughSum
  change _ + _ = ∑ n ∈ roughNumbers d x, w n at parts
  omega


theorem rough_terminal_set {x b : ℕ} (hx : 1 ≤ x) (hs : x < (b+1)^2) :
    roughNumbers (primorial b) x = insert 1 ((Nat.primesLE x).filter (fun n => b < n)) := by
  classical
  ext n
  simp only [roughNumbers, mem_filter, mem_Icc, mem_insert, Nat.mem_primesLE]
  constructor
  · rintro ⟨⟨hn, hnx⟩, hcop⟩
    by_cases h1 : n = 1
    · exact Or.inl h1
    · right
      have hp := Nat.minFac_prime h1
      have hb : b < n.minFac := by
        by_contra! h
        have hd := Nat.dvd_gcd (hp.dvd_primorial_iff.mpr h) (Nat.minFac_dvd n)
        rw [hcop.gcd_eq_one] at hd
        exact hp.not_dvd_one hd
      have prime : n.Prime := by
        by_contra h
        have hsq := Nat.minFac_sq_le_self hn h
        exact (not_le_of_gt hs) (((Nat.pow_le_pow_left hb 2).trans hsq).trans hnx)
      exact ⟨⟨hnx, prime⟩, by simpa [prime.minFac_eq] using hb⟩
  · rintro (rfl | ⟨⟨hnx, prime⟩, hb⟩)
    · exact ⟨⟨le_rfl, hx⟩, Nat.coprime_one_right _⟩
    · exact ⟨⟨prime.pos, hnx⟩, (prime.coprime_iff_not_dvd.mpr
          (fun h => (not_le_of_gt hb) (prime.dvd_primorial_iff.mp h))).symm⟩

theorem rough_terminal (w : ℕ → ℤ) {x b : ℕ} (hx : 1 ≤ x) (hb : b ≤ x)
    (hs : x < (b+1)^2) :
    roughSum w (primorial b) x + ∑ p ∈ Nat.primesLE b, w p =
      w 1 + ∑ p ∈ Nat.primesLE x, w p := by
  classical
  have complement : (Nat.primesLE x).filter (fun n => ¬ b < n) = Nat.primesLE b := by
    ext n
    simp only [mem_filter, Nat.mem_primesLE, not_lt]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.trans hb, h.2⟩, h.1⟩⟩
  have one : 1 ∉ (Nat.primesLE x).filter (fun n => b < n) := by
    simp [Nat.mem_primesLE, Nat.not_prime_one]
  have parts := Finset.sum_filter_add_sum_filter_not (Nat.primesLE x) (fun n => b < n) w
  rw [complement] at parts
  rw [roughSum, rough_terminal_set hx hs, sum_insert one, add_assoc, parts]


def phiEval (w initial : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0, x => initial x
  | b+1, x =>
    let total := phiEval w initial b x
    if (b+1).Prime then total - w (b+1) * phiEval w initial b (x/(b+1)) else total

theorem phiEval_eq (w initial : ℕ → ℤ) (hm : ∀ a b, w (a*b) = w a*w b)
    (hbase : ∀ x, roughSum w 1 x = initial x) (b x : ℕ) :
    phiEval w initial b x = roughSum w (primorial b) x := by
  induction b generalizing x with
  | zero => simpa [phiEval, primorial_zero] using (hbase x).symm
  | succ b ih =>
    simp only [phiEval, ih]
    by_cases hp : (b+1).Prime
    · have inc : primorial (b+1) = primorial b * (b+1) := by
        simp only [primorial_eq_prod_primesLE, Nat.primesLE_succ, if_pos hp,
          Finset.prod_insert (Nat.notMem_primesLE b)]
        exact mul_comm _ _
      have hd : (primorial b).Coprime (b+1) := by
        apply Nat.Coprime.symm
        exact hp.coprime_iff_not_dvd.mpr (fun h => (Nat.not_succ_le_self b) (hp.dvd_primorial_iff.mp h))
      rw [if_pos hp, inc, rough_split w hm hp hd]
    · have inc : primorial (b+1) = primorial b := by
        simp only [primorial_eq_prod_primesLE, Nat.primesLE_succ, if_neg hp]
      rw [if_neg hp, inc]


def phi (b x : ℕ) : ℤ := phiEval (fun _ => 1) (fun x => x) b x

theorem one_prefix (x : ℕ) : roughSum (fun _ => (1 : ℤ)) 1 x = x := by
  simp [roughSum, roughNumbers]

theorem phi_eq (b x : ℕ) : phi b x = roughSum (fun _ => 1) (primorial b) x := by
  exact phiEval_eq _ _ (by intros; simp) one_prefix b x

theorem terminal {x b : ℕ} (hx : 1 ≤ x) (hb : b ≤ x) (hs : x < (b+1)^2) :
    phi b x = 1 + (Nat.primeCounting x : ℤ) - Nat.primeCounting b := by
  have h := rough_terminal (fun _ => (1 : ℤ)) hx hb hs
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one,
    Nat.primesLE_card_eq_primeCounting] at h
  rw [phi_eq]
  omega

theorem ordinary_count {x b : ℕ} (hx : 1 ≤ x) (hb : b ≤ x) (hs : x < (b+1)^2) :
    (Nat.primeCounting x : ℤ) = phi b x + Nat.primeCounting b - 1 := by
  have h := terminal hx hb hs
  omega

end OrdinaryPrimeCount
end

section
namespace OrdinaryPrimeCount
open Finset
def oneWeight (_ : ℕ) : ℤ := 1
def primeWeight (x : ℕ) : ℤ := ∑ p ∈ Nat.primesLE x, oneWeight p
lemma primeWeight_eq (x : ℕ) : primeWeight x = Nat.primeCounting x := by
  simp [primeWeight, oneWeight, Nat.primesLE_card_eq_primeCounting]
lemma phi_terminal {x b : ℕ} (hx : 1 ≤ x) (hb : b ≤ x) (hs : x < (b+1)^2) :
  phi b x = 1 + primeWeight x - primeWeight b := by
  simp only [primeWeight_eq]
  exact terminal hx hb hs
theorem phi_between (x b r : ℕ) (hbr : b ≤ r) :
    phi b x = phi r x +
      ∑ p ∈ Ioc b r, if p.Prime then oneWeight p * phi (p-1) (x/p) else 0 := by
  induction r, hbr using Nat.le_induction with
  | base => simp
  | succ r hbr ih =>
    have combine : Ioc b (r+1) = insert (r+1) (Ioc b r) := by
      ext p
      simp only [mem_Ioc, mem_insert]
      omega
    rw [combine, sum_insert (by simp)]
    simp only [show r+1-1 = r by omega]
    change _ = (if (r+1).Prime then phi r x - oneWeight (r+1) * phi r (x/(r+1))
                else phi r x) + _
    split_ifs <;> omega

/-- Meissel's signed prime-count formula. All other prime sums need arguments at
most x/(b+1) or r. Choosing b near the cube root of x shortens the sieve. -/
theorem meissel {x b r : ℕ} (hx : 1 ≤ x) (hbr : b ≤ r) (hr : r ≤ x)
    (hlo : r^2 ≤ x) (hhi : x < (r+1)^2) (hc : x < (b+1)^3) :
    primeWeight x = phi b x + primeWeight r - 1 -
      ∑ p ∈ Ioc b r, if p.Prime then oneWeight p * (1 + primeWeight (x/p) - primeWeight (p-1))
        else 0 := by
  have split := phi_between x b r hbr
  have finish := phi_terminal hx hr hhi
  have sumEq :
      (∑ p ∈ Ioc b r, if p.Prime then oneWeight p * phi (p-1) (x/p) else 0) =
      ∑ p ∈ Ioc b r, if p.Prime then oneWeight p * (1+primeWeight (x/p)-primeWeight (p-1))
        else 0 := by
    apply sum_congr rfl
    intro p hp
    obtain ⟨hbp,hpr⟩ := mem_Ioc.mp hp
    by_cases pr : p.Prime
    · have hp2 : p * p ≤ x := by
        simpa [pow_two] using (Nat.pow_le_pow_left hpr 2).trans hlo
      have hdiv : p ≤ x/p := (Nat.le_div_iff_mul_le pr.pos).mpr hp2
      have hp3 : x < p^2*p := by
        simpa [pow_succ] using hc.trans_le (Nat.pow_le_pow_left hbp 3)
      have hlast : x/p < (p-1+1)^2 := by
        rw [Nat.sub_add_cancel pr.pos]
        exact (Nat.div_lt_iff_lt_mul pr.pos).mpr hp3
      simp only [if_pos pr, phi_terminal (pr.pos.trans_le hdiv) (by omega : p-1 ≤ x/p) hlast]
    · simp [pr]
  rw [sumEq] at split
  omega

def semiprimeCorrection (x b r : ℕ) : ℤ :=
  ∑ p ∈ Ioc b r, if p.Prime then oneWeight p * (primeWeight (x/p) - primeWeight (p-1)) else 0

theorem meissel_correction {x b r : ℕ} (hx : 1 ≤ x) (hbr : b ≤ r) (hr : r ≤ x)
    (hlo : r^2 ≤ x) (hhi : x < (r+1)^2) (hc : x < (b+1)^3) :
    primeWeight x = phi b x + primeWeight b - 1 - semiprimeCorrection x b r := by
  have h := meissel hx hbr hr hlo hhi hc
  have heq : (∑ p ∈ Ioc b r, if p.Prime then oneWeight p * (1+primeWeight (x/p)-primeWeight (p-1))
      else 0) =
      (∑ p ∈ Ioc b r, if p.Prime then oneWeight p else 0) + semiprimeCorrection x b r := by
    rw [semiprimeCorrection, ← sum_add_distrib]
    apply sum_congr rfl
    intro p _
    split_ifs <;> ring
  have hweight : (∑ p ∈ Ioc b r, if p.Prime then oneWeight p else 0) =
      primeWeight r - primeWeight b := by
    rw [← sum_filter]
    have hset : (Ioc b r).filter Nat.Prime = (Nat.primesLE r).filter (fun p => b < p) := by
      ext p
      simp only [mem_filter, mem_Ioc, Nat.mem_primesLE]
      tauto
    have hcomp : (Nat.primesLE r).filter (fun p => ¬ b < p) = Nat.primesLE b := by
      ext p
      simp only [mem_filter, Nat.mem_primesLE, not_lt]
      exact ⟨fun v => ⟨v.2, v.1.2⟩, fun v => ⟨⟨v.1.trans hbr, v.2⟩, v.1⟩⟩
    have hs := Finset.sum_filter_add_sum_filter_not (Nat.primesLE r) (fun p => b < p) oneWeight
    rw [hcomp] at hs
    rw [hset]
    unfold primeWeight
    omega
  rw [heq, hweight] at h
  omega


end OrdinaryPrimeCount
end

section
namespace OrdinaryPrimeCount
open Finset
lemma oneWeight_mul (a b : ℕ) : oneWeight (a*b) = oneWeight a * oneWeight b := by simp [oneWeight]
def sieveStages (a : ℕ) : ℕ → List ℕ
  | 0 => []
  | k+1 => if a < k+1 ∧ (k+1).Prime then (k+1) :: sieveStages a k else sieveStages a k

theorem sieveStages_empty {a k : ℕ} (h : k ≤ a) : sieveStages a k = [] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [sieveStages, if_neg (fun h' => (Nat.not_lt_of_ge h) h'.1), ih (by omega)]

def cutPhi (w ordinary : ℕ → ℤ) (special : ℕ → ℕ → ℤ) (x cut : ℕ) :
    List ℕ → ℕ → ℤ
  | [], d => ordinary (x/d)
  | p :: ps, d =>
    let excluded := if cut < d*p then special p (x/(d*p)) else cutPhi w ordinary special x cut ps (d*p)
    cutPhi w ordinary special x cut ps d - w p * excluded

theorem cutPhi_eq (w initial : ℕ → ℤ) (x cut a b d : ℕ) (h : a ≤ b) :
    cutPhi w (phiEval w initial a) (fun p => phiEval w initial (p-1)) x cut (sieveStages a b) d =
      phiEval w initial b (x/d) := by
  induction b, h using Nat.le_induction generalizing d with
  | base => rw [sieveStages_empty (le_refl a), cutPhi]
  | succ b h ih =>
    by_cases hp : (b+1).Prime
    · have isStage : a < b+1 ∧ (b+1).Prime := ⟨by omega, hp⟩
      rw [sieveStages, if_pos isStage, cutPhi, phiEval, if_pos hp]
      simp only [ih, Nat.add_sub_cancel, Nat.div_div_eq_div_mul]
      split_ifs <;> rfl
    · rw [sieveStages, if_neg (fun cond => hp cond.2), phiEval, if_neg hp, ih]

theorem leaf_formula (x cut a b : ℕ) (h : a ≤ b) :
    phi b x =
      cutPhi oneWeight (phi a) (fun p => phi (p-1)) x cut (sieveStages a b) 1 := by
  have h' := (cutPhi_eq oneWeight (fun n => (n : ℤ)) x cut a b 1 h).symm
  simp only [Nat.div_one] at h'
  exact h'

/-! For the branch at p the remaining sieve contains exactly the primes below p.
When (x/(d*p)) < p², prime counts determine its value. -/
theorem easy_leaf {p v : ℕ} (hp : p.Prime) (hv : 1 ≤ v) (hv2 : v < p^2) :
    phi (p-1) v = 1 + primeWeight v - primeWeight (min (p-1) v) := by
  by_cases h : p-1 ≤ v
  · rw [min_eq_left h]
    apply phi_terminal hv h
    simpa [Nat.sub_add_cancel hp.pos] using hv2
  · have he : (roughNumbers (primorial (p-1)) v) = {1} := by
      ext n
      simp only [roughNumbers, Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hn,hnv⟩,hc⟩
        by_contra hu
        have hq := Nat.minFac_prime hu
        have hl : n.minFac ≤ p-1 := (Nat.minFac_le hn).trans (hnv.trans (by omega))
        have hd := Nat.dvd_gcd (hq.dvd_primorial_iff.mpr hl) (Nat.minFac_dvd n)
        rw [hc.gcd_eq_one] at hd
        exact hq.not_dvd_one hd
      · rintro rfl
        exact ⟨⟨le_rfl, hv⟩, Nat.coprime_one_right _⟩
    rw [min_eq_right (by omega)]
    rw [phi_eq, roughSum, he, Finset.sum_singleton]
    have hu : oneWeight 1 = 1 := by decide
    omega


abbrev SignedProduct := ℕ × ℤ

def weighFront (terms : List SignedProduct) (f : ℕ → ℤ) : ℤ :=
  (terms.map (fun dc => dc.2 * f dc.1)).sum

def addPrime (w : ℕ → ℤ) (p : ℕ) (dc : SignedProduct) : SignedProduct :=
  (dc.1*p, -(dc.2*w p))

def keptProducts (w : ℕ → ℤ) (cut p : ℕ) (terms : List SignedProduct) : List SignedProduct :=
  ((terms.map (addPrime w p)).filter (fun dc => decide (dc.1 ≤ cut)))

def finishedProducts (w : ℕ → ℤ) (cut p : ℕ) (terms : List SignedProduct) : List SignedProduct :=
  ((terms.map (addPrime w p)).filter (fun dc => decide (cut < dc.1)))

theorem weighFront_append (a b : List SignedProduct) (f : ℕ → ℤ) :
    weighFront (a++b) f = weighFront a f + weighFront b f := by
  simp [weighFront]

theorem expand_front (w k g : ℕ → ℤ) (cut p : ℕ) (terms : List SignedProduct) :
    weighFront terms (fun d => k d - w p * (if cut < d*p then g (d*p) else k (d*p))) =
      weighFront (terms ++ keptProducts w cut p terms) k + weighFront (finishedProducts w cut p terms) g := by
  rw [weighFront_append]
  induction terms with
  | nil => simp [weighFront, keptProducts, finishedProducts]
  | cons dc rest ih =>
    simp only [weighFront, List.map_cons, List.sum_cons] at ih ⊢
    by_cases h : cut < dc.1*p
    · have hn : ¬dc.1*p ≤ cut := Nat.not_le_of_gt h
      simp only [keptProducts, finishedProducts, List.map_cons, List.filter_cons,
        addPrime, h, hn, decide_true, decide_false, Bool.false_eq_true,
        if_false, if_true, List.map_cons, List.sum_cons] at ih ⊢
      linear_combination ih
    · have hn : dc.1*p ≤ cut := Nat.le_of_not_gt h
      simp only [keptProducts, finishedProducts, List.map_cons, List.filter_cons,
        addPrime, h, hn, decide_true, decide_false, Bool.false_eq_true,
        if_false, if_true, List.map_cons, List.sum_cons] at ih ⊢
      linear_combination ih

def batchPhi (w ordinary : ℕ → ℤ) (special : ℕ → ℕ → ℤ) (x cut : ℕ) :
    List ℕ → List SignedProduct → ℤ
  | [], terms => weighFront terms (fun d => ordinary (x/d))
  | p::ps, terms =>
    batchPhi w ordinary special x cut ps (terms ++ keptProducts w cut p terms) +
      weighFront (finishedProducts w cut p terms) (fun d => special p (x/d))

theorem batchPhi_eq (w ordinary : ℕ → ℤ) (special : ℕ → ℕ → ℤ) (x cut : ℕ)
    (ps : List ℕ) (terms : List SignedProduct) :
    batchPhi w ordinary special x cut ps terms =
      weighFront terms (cutPhi w ordinary special x cut ps) := by
  induction ps generalizing terms with
  | nil => rfl
  | cons p ps ih =>
    rw [batchPhi, ih]
    exact (expand_front w _ _ cut p terms).symm

theorem batch_formula (x cut a b : ℕ) (h : a ≤ b) :
    phi b x =
      batchPhi oneWeight (phi a) (fun p => phi (p-1)) x cut (sieveStages a b) [(1,1)] := by
  rw [leaf_formula x cut a b h, batchPhi_eq]
  simp [weighFront]


theorem stages_append {a k b : ℕ} (ha : a ≤ k) (hk : k ≤ b) :
    sieveStages a b = sieveStages k b ++ sieveStages a k := by
  induction b, hk using Nat.le_induction with
  | base => simp [sieveStages_empty (le_refl k)]
  | succ b h ih =>
    by_cases hp : (b+1).Prime
    · simp only [sieveStages, show a < b+1 by omega, show k < b+1 by omega, hp,
        and_self, ↓reduceIte, ih, List.cons_append]
    · simp only [sieveStages, hp, and_false, ↓reduceIte, ih]

def advanceTerms (cut : ℕ) (terms : List SignedProduct) (p : ℕ) : List SignedProduct :=
  terms ++ keptProducts oneWeight cut p terms

def termsBefore (cut b p : ℕ) : List SignedProduct :=
  (sieveStages p b).foldl (advanceTerms cut) [(1,1)]

theorem termsBefore_succ {b k : ℕ} (h : k+1 ≤ b) (cut : ℕ) :
    termsBefore cut b k =
      if (k+1).Prime then advanceTerms cut (termsBefore cut b (k+1)) (k+1)
      else termsBefore cut b (k+1) := by
  unfold termsBefore
  rw [stages_append (a := k) (k := k+1) (by omega) h, List.foldl_append]
  rw [sieveStages, sieveStages_empty (le_refl k)]
  split_ifs <;> simp_all

def rowTerms (xcut b p : ℕ) : List SignedProduct :=
  finishedProducts oneWeight xcut p (termsBefore xcut b p)

def easyValue (p v : ℕ) : ℤ :=
  if v = 0 then 0 else 1 + primeWeight v - primeWeight (min (p-1) v)

theorem easyValue_eq {p v : ℕ} (hp : p.Prime) (hv : v < p^2) :
    easyValue p v = phi (p-1) v := by
  by_cases hz : v = 0
  · subst v
    rw [phi_eq]
    simp [easyValue, roughSum, roughNumbers]
  · simpa [easyValue, hz] using (easy_leaf hp (by omega) hv).symm

def easyRow (x cut b p : ℕ) : ℤ := weighFront
  ((rowTerms cut b p).filter (fun dc => decide (x/dc.1 < p^2)))
  (fun d => easyValue p (x/d))

def hardRow (x cut b p : ℕ) : ℤ := weighFront
  ((rowTerms cut b p).filter (fun dc => decide (p^2 ≤ x/dc.1)))
  (fun d => phi (p-1) (x/d))

theorem row_split (x cut b p : ℕ) (hp : p.Prime) :
    weighFront (rowTerms cut b p) (fun d => phi (p-1) (x/d)) =
    easyRow x cut b p + hardRow x cut b p := by
  unfold easyRow hardRow
  generalize rowTerms cut b p = terms
  induction terms with
  | nil => simp [weighFront]
  | cons dc ds ih =>
    simp only [weighFront, List.map_cons, List.sum_cons] at ih ⊢
    by_cases h : x/dc.1 < p^2
    · simp only [List.filter_cons, h, Nat.not_le_of_gt h, decide_false, decide_true,
        Bool.false_eq_true, if_true, if_false, List.map_cons, List.sum_cons, easyValue_eq hp h]
      omega
    · simp only [List.filter_cons, h, Nat.le_of_not_gt h, decide_false, decide_true,
        Bool.false_eq_true, if_true, if_false, List.map_cons, List.sum_cons]
      omega

def easyTotal (x cut a b : ℕ) : ℤ :=
  ∑ p ∈ Ioc a b, if p.Prime then easyRow x cut b p else 0

def hardTotal (x cut a b : ℕ) : ℤ :=
  ∑ p ∈ Ioc a b, if p.Prime then hardRow x cut b p else 0

def ordinaryTotal (x cut a b : ℕ) : ℤ :=
  weighFront (termsBefore cut b a) (fun d => phi a (x/d))

theorem phi_three_classes {x cut a b : ℕ} (hb : a ≤ b) :
    phi b x = ordinaryTotal x cut a b + easyTotal x cut a b + hardTotal x cut a b := by
  let B (k : ℕ) := batchPhi oneWeight (phi a) (fun p => phi (p-1)) x cut
    (sieveStages a k) (termsBefore cut b k)
  have through (k : ℕ) (hak : a ≤ k) (hkb : k ≤ b) : B k = ordinaryTotal x cut a b +
      (∑ p ∈ Ioc a k, if p.Prime then easyRow x cut b p else 0) +
      (∑ p ∈ Ioc a k, if p.Prime then hardRow x cut b p else 0) := by
    induction k, hak using Nat.le_induction with
    | base => simp [B, sieveStages_empty (le_refl a), batchPhi, ordinaryTotal]
    | succ k hak ih =>
      have prior := ih (by omega)
      have intv : Ioc a (k+1) = insert (k+1) (Ioc a k) := by
        ext n
        simp only [mem_Ioc, mem_insert]
        omega
      rw [intv, sum_insert (by simp), sum_insert (by simp)]
      dsimp only [B] at prior ⊢
      rw [sieveStages]
      by_cases hp : (k+1).Prime
      · have hs : a < k+1 ∧ (k+1).Prime := ⟨by omega, hp⟩
        rw [if_pos hs, batchPhi, if_pos hp, if_pos hp]
        have frontier := termsBefore_succ hkb cut
        rw [if_pos hp] at frontier
        change _ = advanceTerms cut _ _ at frontier
        rw [show termsBefore cut b (k+1) ++ keptProducts oneWeight cut (k+1)
             (termsBefore cut b (k+1)) = termsBefore cut b k from frontier.symm, prior]
        have h := row_split x cut b (k+1) hp
        unfold rowTerms at h
        omega
      · rw [if_neg (fun q => hp q.2), if_neg hp, if_neg hp, zero_add, zero_add]
        have hf := termsBefore_succ hkb cut
        rw [if_neg hp] at hf
        rwa [← hf]
  have doneAt := through b hb (le_refl b)
  have start : termsBefore cut b b = [(1,1)] := by simp [termsBefore, sieveStages_empty]
  dsimp only [B] at doneAt
  rw [start, ← batch_formula x cut a b hb] at doneAt
  exact doneAt



end OrdinaryPrimeCount
end

section
namespace OrdinaryPrimeCount
theorem mem_stages {a b q : ℕ} :
    q ∈ sieveStages a b ↔ a < q ∧ q ≤ b ∧ q.Prime := by
  induction b with
  | zero => simp [sieveStages]; omega
  | succ b ih =>
    rw [sieveStages]
    split_ifs with h
    · simp only [List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨h₁,h₂,h₃⟩)
        · exact ⟨h.1, le_rfl, h.2⟩
        · exact ⟨h₁, by omega, h₃⟩
      · rintro ⟨ha,hb,hp⟩
        by_cases e : q = b+1
        · exact Or.inl e
        · exact Or.inr ⟨ha, by omega, hp⟩
    · rw [ih]
      constructor
      · rintro ⟨h₁,h₂,h₃⟩
        exact ⟨h₁, by omega, h₃⟩
      · rintro ⟨h₁,h₂,h₃⟩
        have hn : q ≠ b+1 := by intro e; subst q; exact h ⟨h₁,h₃⟩
        exact ⟨h₁, by omega, h₃⟩

theorem stages_nodup (a b : ℕ) : (sieveStages a b).Nodup := by
  induction b with
  | zero => simp [sieveStages]
  | succ b ih =>
    rw [sieveStages]
    split_ifs <;> simp [ih, mem_stages]

def fastStages (a b : ℕ) : List ℕ :=
  OrdinaryPrefix.ds2700.reverse.filter (fun q => decide (a < q ∧ q ≤ b))

theorem stages_desc (a b : ℕ) : (sieveStages a b).Pairwise (· > ·) := by
  induction b with
  | zero => simp [sieveStages]
  | succ b ih =>
    rw [sieveStages]
    split_ifs
    · apply List.pairwise_cons.mpr
      exact ⟨fun q h => Nat.lt_succ_of_le (mem_stages.mp h).2.1, ih⟩
    · exact ih

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem primeList_chain : OrdinaryPrefix.ds2700.IsChain (· < ·) := by decide +kernel

theorem fastStages_eq {a b : ℕ} (hb : b ≤ 2700) : sieveStages a b = fastStages a b := by
  apply List.Pairwise.eq_of_mem_iff (stages_desc a b)
  · apply List.Pairwise.filter
    apply List.pairwise_reverse.mpr
    exact List.isChain_iff_pairwise.mp primeList_chain
  · intro q
    simp only [mem_stages, fastStages, List.mem_filter, List.mem_reverse,
      OrdinaryPrefix.ds2700_correct, decide_eq_true_eq]
    exact ⟨fun h => ⟨⟨h.2.2, h.2.1.trans hb⟩, h.1, h.2.1⟩,
      fun h => ⟨h.2.1, h.2.2, h.1.1⟩⟩


def fastTermsBefore (cut b p : ℕ) : List SignedProduct :=
  (fastStages p b).foldl (advanceTerms cut) [(1,1)]

lemma fastTermsBefore_eq {cut b p : ℕ} (hb : b ≤ 2700) :
    fastTermsBefore cut b p = termsBefore cut b p := by
  unfold fastTermsBefore termsBefore
  rw [fastStages_eq hb]

def originalQueries (x cut b p : ℕ) : List (ℕ × ℤ) :=
  ((finishedProducts oneWeight cut p (fastTermsBefore cut b p)).filter
    (fun dc => decide (p^2 ≤ x/dc.1))).map (fun dc => (x/dc.1,dc.2))

lemma originalQueries_eq {x cut b p : ℕ} (hb : b ≤ 2700) :
    originalQueries x cut b p = ((rowTerms cut b p).filter
      (fun dc => decide (p^2 ≤ x/dc.1))).map (fun dc => (x/dc.1,dc.2)) := by
  unfold originalQueries rowTerms
  rw [fastTermsBefore_eq hb]

end OrdinaryPrimeCount
end

section
namespace A247603Certificate
open OrdinaryPrimeCount

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def ordinary_37 : ordinaryTotal 14466630 243 17 243 = 1105208 := by
  unfold ordinaryTotal
  rw [← fastTermsBefore_eq (by decide : 243 ≤ 2700)]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def ordinary_40 : ordinaryTotal 53273600 376 17 376 = 3408445 := by
  unfold ordinaryTotal
  rw [← fastTermsBefore_eq (by decide : 376 ≤ 2700)]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def ordinary_32 : ordinaryTotal 74938112 421 17 421 = 4523403 := by
  unfold ordinaryTotal
  rw [← fastTermsBefore_eq (by decide : 421 ≤ 2700)]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def ordinary_23 : ordinaryTotal 187021165 571 17 571 = 9848318 := by
  unfold ordinaryTotal
  rw [← fastTermsBefore_eq (by decide : 571 ≤ 2700)]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def ordinary_41 : ordinaryTotal 476487486 781 17 781 = 21601227 := by
  unfold ordinaryTotal
  rw [← fastTermsBefore_eq (by decide : 781 ≤ 2700)]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def ordinary_31 : ordinaryTotal 16501714563 2545 17 2545 = 414468121 := by
  unfold ordinaryTotal
  rw [← fastTermsBefore_eq (by decide : 2545 ≤ 2700)]
  decide +kernel

end A247603Certificate
end

section
namespace A247603Certificate
open OrdinaryPrimeCount

theorem count_of_totals {x b r answer pb : ℕ} {o e h c : ℤ}
    (bounds : 1 ≤ x ∧ 17 ≤ b ∧ b ≤ r ∧ r ≤ x ∧ r^2 ≤ x ∧ x < (r+1)^2 ∧ x < (b+1)^3)
    (countB : Nat.primeCounting b = pb)
    (ordinary : ordinaryTotal x b 17 b = o) (easy : easyTotal x b 17 b = e)
    (hard : hardTotal x b 17 b = h) (correction : semiprimeCorrection x b r = c)
    (total : o + e + h + pb - 1 - c = (answer : ℤ)) : Nat.primeCounting x = answer := by
  obtain ⟨hx,ha,hbr,hr,hlo,hhi,hc⟩ := bounds
  have eqn := meissel_correction hx hbr hr hlo hhi hc
  rw [phi_three_classes (a := 17) (cut := b) ha, ordinary, easy, hard, correction,
    primeWeight_eq, primeWeight_eq, countB, total] at eqn
  exact_mod_cast eqn

theorem from_23 (easy : easyTotal 187021165 571 17 571 = 1171360)
    (hard : hardTotal 187021165 571 17 571 = 5535834) (corr : semiprimeCorrection 187021165 571 13675 = 6156512) :
    Nat.primeCounting 187021165 = 10399104 := by
  have hb : Nat.primeCounting 571 = 105 :=
    (OrdinaryPrefix.countAt_eq (by decide)).symm.trans (by decide +kernel)
  exact count_of_totals (by decide) hb ordinary_23 easy hard corr (by decide)

theorem from_31 (easy : easyTotal 16501714563 2545 17 2545 = 91642412)
    (hard : hardTotal 16501714563 2545 17 2545 = 681455050) (corr : semiprimeCorrection 16501714563 2545 128458 = 453427458) :
    Nat.primeCounting 16501714563 = 734138496 := by
  have hb : Nat.primeCounting 2545 = 372 :=
    (OrdinaryPrefix.countAt_eq (by decide)).symm.trans (by decide +kernel)
  exact count_of_totals (by decide) hb ordinary_31 easy hard corr (by decide)

theorem from_32 (easy : easyTotal 74938112 421 17 421 = 491313)
    (hard : hardTotal 74938112 421 17 421 = 1935172) (corr : semiprimeCorrection 74938112 421 8656 = 2559049) :
    Nat.primeCounting 74938112 = 4390920 := by
  have hb : Nat.primeCounting 421 = 82 :=
    (OrdinaryPrefix.countAt_eq (by decide)).symm.trans (by decide +kernel)
  exact count_of_totals (by decide) hb ordinary_32 easy hard corr (by decide)

theorem from_37 (easy : easyTotal 14466630 243 17 243 = 101331)
    (hard : hardTotal 14466630 243 17 243 = 258994) (corr : semiprimeCorrection 14466630 243 3803 = 527137) :
    Nat.primeCounting 14466630 = 938448 := by
  have hb : Nat.primeCounting 243 = 53 :=
    (OrdinaryPrefix.countAt_eq (by decide)).symm.trans (by decide +kernel)
  exact count_of_totals (by decide) hb ordinary_37 easy hard corr (by decide)

theorem from_40 (easy : easyTotal 53273600 376 17 376 = 350171)
    (hard : hardTotal 53273600 376 17 376 = 1281371) (corr : semiprimeCorrection 53273600 376 7298 = 1854600) :
    Nat.primeCounting 53273600 = 3185460 := by
  have hb : Nat.primeCounting 376 = 74 :=
    (OrdinaryPrefix.countAt_eq (by decide)).symm.trans (by decide +kernel)
  exact count_of_totals (by decide) hb ordinary_40 easy hard corr (by decide)

theorem from_41 (easy : easyTotal 476487486 781 17 781 = 2949957)
    (hard : hardTotal 476487486 781 17 781 = 15666677) (corr : semiprimeCorrection 476487486 781 21828 = 15037725) :
    Nat.primeCounting 476487486 = 25180272 := by
  have hb : Nat.primeCounting 781 = 137 :=
    (OrdinaryPrefix.countAt_eq (by decide)).symm.trans (by decide +kernel)
  exact count_of_totals (by decide) hb ordinary_41 easy hard corr (by decide)

end A247603Certificate
end

section
namespace OrdinaryPrimeCount
open Finset
theorem stage_sum (f : ℕ → ℤ) {a b : ℕ} (h : a ≤ b) :
    ((sieveStages a b).map f).sum = ∑ p ∈ Ioc a b, if p.Prime then f p else 0 := by
  induction b, h using Nat.le_induction with
  | base => simp [sieveStages_empty]
  | succ b h ih =>
    have hi : Ioc a (b+1) = insert (b+1) (Ioc a b) := by
      ext p
      simp only [mem_Ioc, mem_insert]
      omega
    rw [hi, sum_insert (by simp), sieveStages]
    by_cases hp : (b+1).Prime
    · have hh : a < b+1 ∧ (b+1).Prime := ⟨by omega, hp⟩
      simp [hh, ih]
    · simp [hp, ih]


def leafQueries (x p : ℕ) (dc : ℕ × ℤ) : List (ℕ × ℤ) :=
  let v := x/dc.1
  if v=0 then [] else [(v,dc.2),(min (p-1) v,-dc.2)]

def leafConstant (x : ℕ) (dc : ℕ × ℤ) : ℤ := if x/dc.1=0 then 0 else dc.2

lemma leaf_value (x p : ℕ) (dc : ℕ × ℤ) :
    dc.2 * easyValue p (x/dc.1) = leafConstant x dc + weighFront (leafQueries x p dc) primeWeight := by
  by_cases h : x/dc.1=0
  · simp only [leafQueries,leafConstant,easyValue,h,if_true,weighFront,List.map_nil,List.sum_nil,mul_zero,add_zero]
  · simp only [leafQueries,leafConstant,easyValue,h,if_false,weighFront,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil]
    ring

def easyTerms (x cut b p : ℕ) :=
  (finishedProducts oneWeight cut p (fastTermsBefore cut b p)).filter
    (fun dc => decide (x/dc.1 < p^2))

def rowEasyQueries (x cut b p : ℕ) := (easyTerms x cut b p).flatMap (leafQueries x p)
def rowEasyConstant (x cut b p : ℕ) : ℤ := ((easyTerms x cut b p).map (leafConstant x)).sum

lemma row_easy_value {x cut b p : ℕ} (hb : b ≤ 2700) :
    easyRow x cut b p = rowEasyConstant x cut b p + weighFront (rowEasyQueries x cut b p) primeWeight := by
  unfold easyRow rowTerms
  rw [←fastTermsBefore_eq hb]
  change weighFront (easyTerms x cut b p) (fun d => easyValue p (x/d)) = _
  unfold rowEasyConstant rowEasyQueries
  generalize easyTerms x cut b p = terms
  induction terms with
  | nil => simp [weighFront]
  | cons dc ds ih =>
    simp only [weighFront,List.map_cons,List.sum_cons,List.flatMap_cons,List.map_append,List.sum_append] at ih ⊢
    have h := leaf_value x p dc
    unfold weighFront at h
    linear_combination h + ih

end OrdinaryPrimeCount
end

section
namespace OrdinaryWeighted
open OrdinaryPrefix SunPrimeNumeric

def score (qs : List (ℕ × ℤ)) : ℤ :=
  (qs.map fun q => q.2 * (Nat.primeCounting q.1 : ℤ)).sum

def localEval (qs : List (ℕ × ℤ)) (origin base t mask : ℕ) : ℤ :=
  (qs.map fun q => q.2 * ((base + wordCount t (mask % 2^(q.1 - origin)) : ℕ) : ℤ)).sum

theorem block_sound {i : ℕ} (hi : i < 27) (qs : List (ℕ × ℤ))
    (inside : ∀ q ∈ qs, edge i ≤ q.1 ∧ q.1 ≤ edge i + width) :
    localEval qs (edge i) boundaries[i]! 14 (primeMask i) = score qs := by
  unfold score localEval
  apply congrArg List.sum
  apply List.map_congr_left
  intro q hq
  have ⟨lo,hu⟩ := inside q hq
  have lew : q.1 - edge i ≤ width := by omega
  rw [boundaries_checked ⟨i, by omega⟩, bases_correct _ (by omega), ← rank_at hi lew,
    Nat.add_sub_of_le lo]

theorem first_sound (qs : List (ℕ × ℤ)) (inside : ∀ q ∈ qs, 64 ≤ q.1 ∧ q.1 ≤ 4096) :
    localEval qs 64 18 8 firstMask = score qs := by
  unfold score localEval
  apply congrArg List.sum
  apply List.map_congr_left
  intro q hq
  have ⟨lo,hi⟩ := inside q hq
  rw [← first_correct _ lo hi]

theorem score_append (a b : List (ℕ × ℤ)) : score (a++b) = score a + score b := by
  simp [score]

end OrdinaryWeighted
end

section
namespace SunPrimePermutation.WordRank

private def rep (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => 1 + b*rep b n

private theorem rep_key {b : ℕ} (hb : 1 ≤ b) (n : ℕ) : (b-1)*rep b n+1 = b^n := by
  induction n with
  | zero => simp [rep]
  | succ n h =>
    rw [rep, pow_succ, ← h]
    calc
      _ = ((b-1)*rep b n)*b + ((b-1)+1) := by ring
      _ = _ := by rw [Nat.sub_add_cancel hb]; ring

def mask (w n m : ℕ) : ℕ := m*((2^(w*n)-1)/(2^w-1))

private theorem mask_rep {w : ℕ} (hw : 0 < w) (n m : ℕ) :
    mask w n m = m*rep (2^w) n := by
  have h : 1 < 2^w := Nat.one_lt_two_pow hw.ne'
  unfold mask
  rw [pow_mul, ← rep_key h.le, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by omega)]

theorem mask_succ {w : ℕ} (hw : 0 < w) (n m : ℕ) :
    mask w (n+1) m = 2^w*mask w n m + m := by
  rw [mask_rep hw, mask_rep hw, rep]
  ring

def extract (k n m : ℕ) := (n >>> k) &&& m

theorem extract_split {w a b k x y : ℕ} (ha : a < 2^w) (hb : b < 2^(w-k)) (hk : k ≤ w) :
    extract k (2^w*x+a) (2^w*y+b) = 2^w*extract k x y + extract k a b := by
  have hb' : b < 2^w := hb.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have lowBound : extract k a b < 2^w := (Nat.and_le_right ..).trans_lt hb'
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_two_pow_mul_add _ lowBound]
  simp only [extract, Nat.testBit_and, Nat.testBit_shiftRight,
    Nat.testBit_two_pow_mul_add _ ha, Nat.testBit_two_pow_mul_add _ hb']
  by_cases hj : j < w
  · by_cases h : k+j < w
    · simp [hj, h]
    · have zero : b.testBit j = false := Nat.testBit_lt_two_pow
        (hb.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [hj,zero]
  · have high : ¬ k+j < w := by omega
    simp [hj, high, show k+j-w=k+(j-w) by omega]

def step (k n m : ℕ) := extract 0 n m + extract k n m

theorem step_split {w a b k x y : ℕ} (ha : a < 2^w) (hb : b < 2^(w-k)) (hk : k ≤ w) :
    step k (2^w*x+a) (2^w*y+b) = 2^w*step k x y + step k a b := by
  have hb' : b < 2^(w-0) := hb.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  simp only [step, extract_split ha hb' (Nat.zero_le w), extract_split ha hb hk]
  ring

def pack (w : ℕ) : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | g+1, f => 2^w * pack w g (fun i => f (i+1)) + f 0

theorem step_pair {w a b : ℕ} (ha : a < 2^w) (hb : b < 2^w) :
    step w (2^w*b+a) (2^w-1) = a+b := by
  simp only [step, extract, Nat.and_two_pow_sub_one_eq_mod,
    Nat.shiftRight_eq_div_pow, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt ha,
    Nat.mul_add_div (Nat.two_pow_pos w), Nat.div_eq_of_lt ha, Nat.add_zero, Nat.mod_eq_of_lt hb,
    pow_zero, Nat.div_one]

theorem merge_pairs {w : ℕ} (hw : 0 < w) (g : ℕ) (f : ℕ → ℕ) (hf : ∀ i, f i < 2^w) :
    step w (pack w (2*g) f) (mask (w+w) g (2^w-1)) =
      pack (w+w) g (fun i => f (2*i) + f (2*i+1)) := by
  induction g generalizing f with
  | zero => simp [pack, mask, step, extract]
  | succ g ih =>
    let f' := fun i => f (i+2)
    have unpack : pack w (2*(g+1)) f =
        2^(w+w)*pack w (2*g) f' + (2^w*f 1 + f 0) := by
      rw [show 2*(g+1) = (2*g+1)+1 by omega, pack, pack, pow_add]
      dsimp [f']
      ring
    have hv : 2^w*f 1 + f 0 < 2^(w+w) := by
      rw [pow_add]
      have h := Nat.mul_le_mul_left (2^w) (show f 1+1 ≤ 2^w from hf 1)
      rw [Nat.mul_succ] at h
      have := hf 0
      omega
    have hm : 2^w-1 < 2^(w+w-w) := by rw [Nat.add_sub_cancel]; exact Nat.sub_lt (Nat.two_pow_pos w) (by decide)
    rw [unpack, mask_succ (by omega), step_split hv hm (by omega), step_pair (hf 0) (hf 1),
      ih f' (fun i => hf (i+2)), pack]
    congr 2

def sums (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, i => f i
  | s+1, i => sums f s (2*i) + sums f s (2*i+1)

theorem sums_bound {f : ℕ → ℕ} (hf : ∀ i, f i ≤ 1) (s i : ℕ) : sums f s i ≤ 2^s := by
  induction s generalizing i with
  | zero => exact hf i
  | succ s ih =>
    rw [sums, pow_succ]
    have h := Nat.add_le_add (ih (2*i)) (ih (2*i+1))
    omega

def packedPop : ℕ → ℕ → ℕ → ℕ
  | 0, g, x => x % 2^g
  | s+1, g, x => step (2^s) (packedPop s (2*g) x) (mask (2^s+2^s) g (2^(2^s)-1))

def bits (x i : ℕ) := (x.testBit i).toNat

theorem pack_bits (g x : ℕ) : pack 1 g (bits x) = x%2^g := by
  induction g generalizing x with
  | zero => simp [pack, Nat.mod_one]
  | succ g ih =>
    have hf : (fun i => bits x (i+1)) = bits (x/2) := by
      funext i
      simp [bits, Nat.testBit_add_one]
    rw [pack, hf, ih, show 2^(g+1) = 2*2^g by rw [pow_succ, Nat.mul_comm], Nat.mod_mul]
    simp only [bits, pow_one, Nat.testBit_zero]
    have hm := Nat.mod_lt x (by decide : 0 < 2)
    rcases (show x%2 = 0 ∨ x%2 = 1 by omega) with hx | hx <;> simp [hx, Nat.add_comm]

theorem packedPop_eq (s g x : ℕ) :
    packedPop s g x = pack (2^s) g (sums (bits x) s) := by
  induction s generalizing g with
  | zero => exact (pack_bits g x).symm
  | succ s ih =>
    rw [packedPop, ih, merge_pairs (Nat.two_pow_pos _), pow_succ, Nat.mul_two]
    · rfl
    · intro i
      apply lt_of_le_of_lt (sums_bound (fun j => Bool.toNat_le _) _ _)
      exact Nat.lt_two_pow_self


open Finset

theorem pack_mod (g : ℕ) (f : ℕ → ℕ) :
    pack 32 g f ≡ ∑ i ∈ range g, f i [MOD 4294967295] := by
  induction g generalizing f with
  | zero => simp only [pack, range_zero, sum_empty]; rfl
  | succ g ih =>
    rw [pack, sum_range_succ' f g]
    have b : 2^32 ≡ 1 [MOD 4294967295] := by decide
    simpa only [one_mul] using (b.mul (ih (fun i => f (i+1)))).add (Nat.ModEq.refl (f 0))

theorem sum_pairs (f : ℕ → ℕ) (g : ℕ) :
    (∑ i ∈ range g, (f (2*i)+f (2*i+1))) = ∑ i ∈ range (2*g), f i := by
  induction g with
  | zero => simp
  | succ g ih =>
    rw [sum_range_succ, ih, show 2*(g+1) = (2*g+1)+1 by omega,
      sum_range_succ f (2*g+1), sum_range_succ f (2*g)]
    omega

theorem total_sums (f : ℕ → ℕ) (s g : ℕ) :
    (∑ i ∈ range g, sums f s i) = ∑ i ∈ range (2^s*g), f i := by
  induction s generalizing g with
  | zero => simp [sums]
  | succ s ih =>
    simp only [sums, sum_pairs, ih]
    rw [pow_succ, Nat.mul_assoc]

def fastCount (g x : ℕ) : ℕ := packedPop 5 g x % 4294967295

theorem bits_card (x n : ℕ) : (∑ i ∈ range n, bits x i) =
    ((range n).filter (fun i => x.testBit i)).card := by
  calc
    _ = ∑ i ∈ range n, if x.testBit i then 1 else 0 := by
      apply sum_congr rfl
      intro i _
      cases h : x.testBit i <;> simp [bits, h]
    _ = _ := by simpa using (sum_boole (R := ℕ) (fun i => x.testBit i = true) (range n))

theorem fastCount_eq (g x : ℕ) (hg : 32*g < 4294967295) :
    fastCount g x = ((range (32*g)).filter (fun i => x.testBit i)).card := by
  unfold fastCount
  rw [packedPop_eq]
  change pack 32 g (sums (bits x) 5) % 4294967295 = _
  rw [show pack 32 g (sums (bits x) 5) % 4294967295 =
      (∑ i ∈ range g, sums (bits x) 5 i) % 4294967295 from pack_mod .., total_sums]
  change (∑ i ∈ range (32*g), bits x i) % 4294967295 = _
  rw [bits_card]
  apply Nat.mod_eq_of_lt
  exact lt_of_le_of_lt ((card_le_card (filter_subset _ _)).trans_eq (card_range _)) hg

theorem fastCount_reference (x : ℕ) :
    fastCount 8192 x = SunPrimeNumeric.wordCount 14 x := by
  rw [fastCount_eq _ _ (by decide), SunPrimeNumeric.wordCount_eq _ _ (by decide)]
  rfl

end SunPrimePermutation.WordRank

namespace SunPrimePermutation.WordRank
open Finset

theorem pack_append (w l r : ℕ) (f : ℕ → ℕ) :
    pack w (l+r) f = 2^(w*l) * pack w r (fun i => f (i+l)) + pack w l f := by
  induction l generalizing f with
  | zero => simp [pack]
  | succ l ih =>
    rw [Nat.succ_add, pack, ih, pack, Nat.mul_succ, pow_add]
    simp only [Nat.add_assoc]
    ring

theorem pack_bound (w l : ℕ) (f : ℕ → ℕ) (hf : ∀ i, f i < 2^w) :
    pack w l f < 2^(w*l) := by
  induction l generalizing f with
  | zero => simp [pack]
  | succ l ih =>
    rw [pack, Nat.mul_succ, pow_add, Nat.mul_comm (2^(w*l))]
    have h := Nat.mul_le_mul_left (2^w) (ih (fun i => f (i+1)) (fun i => hf _) :
      pack w l (fun i => f (i+1))+1 ≤ 2^(w*l))
    rw [Nat.mul_succ] at h
    have := hf 0
    omega

theorem bank_prefix {q g : ℕ} (x : ℕ) (hq : q ≤ g) :
    packedPop 5 g x % 2^(32*q) = packedPop 5 q x := by
  simp only [packedPop_eq]
  change pack 32 g _ % _ = pack 32 q _
  rw [show g = q + (g-q) by omega, pack_append, Nat.mul_add_mod_self_left]
  apply Nat.mod_eq_of_lt
  apply pack_bound
  intro i
  apply lt_of_le_of_lt (sums_bound (fun j => Bool.toNat_le _) _ _)
  decide

def prefixFromBank (bank x k : ℕ) : ℕ :=
  let q := k/32
  let r := k%32
  let w := (x >>> (32*q)) % 4294967296
  bank % 2^(32*q) % 4294967295 + ∑ i ∈ range r, bits w i

theorem prefix_sound (x k : ℕ) (hk : k ≤ 262144) :
    prefixFromBank (packedPop 5 8192 x) x k = SunPrimeNumeric.wordCount 14 (x%2^k) := by
  have hq : k/32 ≤ 8192 := by omega
  have hg : 32*(k/32) < 4294967295 := by omega
  unfold prefixFromBank
  dsimp only
  rw [bank_prefix x hq]
  change fastCount (k/32) x + _ = _
  rw [fastCount_eq _ _ hg, ← bits_card, SunPrimeNumeric.wordCount_eq _ _ (by decide)]
  have split : 32*(k/32)+k%32 = k := by omega
  have hi : (∑ i ∈ range (k%32), bits ((x >>> (32*(k/32))) % 4294967296) i) =
      ∑ i ∈ range (k%32), bits x (32*(k/32)+i) := by
    apply sum_congr rfl
    intro i hm
    have lt : i < 32 := by have := mem_range.mp hm; omega
    apply congrArg Bool.toNat
    exact (Nat.testBit_mod_two_pow (x >>> (32*(k/32))) 32 i).trans
      (by simp only [lt, decide_true, Bool.true_and, Nat.testBit_shiftRight])
  have eqSets : (range k).filter (fun i => x.testBit i) =
      (range 262144).filter (fun i => (x%2^k).testBit i) := by
    ext i
    simp only [mem_filter, mem_range, Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨hl,hb⟩
      exact ⟨hl.trans_le hk,hl,hb⟩
    · exact fun h => h.2
  exact ((congrArg (fun y => _ + y) hi).trans
    ((sum_range_add (f := bits x) (32*(k/32)) (k%32)).symm.trans
      (by rw [split]; exact bits_card x k))).trans (congrArg Finset.card eqSets)


end SunPrimePermutation.WordRank

namespace OrdinaryRank
open Finset SunPrimePermutation SunPrimePermutation.WordRank SunPrimeNumeric

def cumulative (x : ℕ) : ℕ :=
  let b := packedPop 5 8192 x
  ((((b%4294967295) <<< 262144)-b)/4294967295)

def pop32 (v : ℕ) : ℕ :=
  let a := (v &&& 1431655765) + ((v>>>1) &&& 1431655765)
  let b := (a &&& 858993459) + ((a>>>2) &&& 858993459)
  let c := (b &&& 252645135) + ((b>>>4) &&& 252645135)
  let d := (c &&& 16711935) + ((c>>>8) &&& 16711935)
  (d &&& 65535)+((d>>>16) &&& 65535)

def lookup (bank bits k : ℕ) : ℕ :=
  let q := k/32
  let r := k%32
  let a := if q=0 then 0 else (bank >>> (32*(q-1)))%4294967296
  let w := (bits >>> (32*q)) &&& (2^r-1)
  a+pop32 w

private theorem pack_snoc (f : ℕ → ℕ) (n : ℕ) :
    pack 32 (n+1) f = 2^(32*n)*f n+pack 32 n f := by
  calc
    _ = 2^(32*n)*pack 32 1 (fun i => f (i+n))+pack 32 n f := pack_append 32 n 1 f
    _ = _ := by simp [pack]

private theorem telescoping (f : ℕ → ℕ) (g : ℕ) :
    4294967295*pack 32 g (fun j => ∑ i ∈ range (j+1), f i) + pack 32 g f =
    2^(32*g)*(∑ i ∈ range g, f i) := by
  induction g with
  | zero => simp [pack]
  | succ g ih =>
    rw [pack_snoc,pack_snoc,Finset.sum_range_succ,Nat.mul_succ,pow_add]
    simp only [Finset.sum_range_succ]
    let a := 2^(32*g)
    let total := ∑ i ∈ range g, f i
    let pp := pack 32 g (fun j => ∑ i ∈ range (j+1), f i)
    let bb := pack 32 g f
    change 4294967295*pp+bb=a*total at ih
    change 4294967295*(a*(total+f g)+_)+(a*f g+bb)=(a*4294967296)*(total+f g)
    have hpp : (pack 32 g (fun j => (∑ i ∈ range j, f i)+f j)) = pp := by
      simp only [pp,Finset.sum_range_succ]
    rw [hpp]
    calc
      _ = a*(4294967295*(total+f g)+f g)+(4294967295*pp+bb) := by ring
      _ = _ := by rw [ih]; ring

private theorem sum_bound {f : ℕ → ℕ} (hf : ∀ i, f i≤32) (g : ℕ) :
    (∑ i ∈ range g, f i)≤g*32 := by
  simpa using
    (Finset.sum_le_sum (s := range g) (f := f) (g := fun _ => 32) (fun i _ => hf i))

private theorem prefix_formula (g : ℕ) (f : ℕ → ℕ) (ht : (∑ i ∈ range g,f i)<4294967295) :
    ((((pack 32 g f%4294967295) <<< (32*g))-pack 32 g f)/4294967295) =
    pack 32 g (fun j => ∑ i ∈ range (j+1),f i) := by
  have hmod := pack_mod g f
  change (pack 32 g f)%4294967295 = (∑ i ∈ range g,f i)%4294967295 at hmod
  rw [Nat.mod_eq_of_lt ht] at hmod
  rw [hmod,Nat.shiftLeft_eq,Nat.mul_comm _ (2^(32*g)),← telescoping f g,
    Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (by decide)]

theorem cumulative_eq (x : ℕ) :
    cumulative x = pack 32 8192 (fun j => ∑ i ∈ range (j+1), sums (bits x) 5 i) := by
  let f := sums (bits x) 5
  have hsmall (i : ℕ) : f i≤32 := sums_bound (fun j => Bool.toNat_le _) 5 i
  have ht : (∑ i ∈ range 8192,f i) < 4294967295 :=
    (sum_bound hsmall 8192).trans_lt (by decide)
  simpa only [cumulative,packedPop_eq,show 2^5=32 by decide,show 32*8192=262144 by decide] using
    prefix_formula 8192 f ht

private theorem pack_digit {g i : ℕ} {f : ℕ → ℕ} (hi : i<g) (hf : ∀ j<g, f j<4294967296) :
    ((pack 32 g f >>> (32*i)) % 4294967296) = f i := by
  induction g generalizing i f with
  | zero => omega
  | succ g ih =>
    cases i with
    | zero =>
      simp only [pack,Nat.mul_zero,Nat.shiftRight_zero]
      change (4294967296*pack 32 g (fun i => f (i+1))+f 0)%4294967296=f 0
      rw [Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt (hf 0 (by omega))]
    | succ i =>
      have h := ih (f := fun j => f (j+1)) (i := i) (by omega) (fun j hj => hf _ (by omega))
      rw [pack,show 32*(i+1)=32+32*i by omega,Nat.shiftRight_add]
      have low := hf 0 (by omega)
      have hsplit : (2^32*pack 32 g (fun j => f (j+1))+f 0) >>> 32 =
          pack 32 g (fun j => f (j+1)) := by
        rw [Nat.shiftRight_eq_div_pow,Nat.mul_add_div (by decide),show 2^32=4294967296 by decide,
          Nat.div_eq_of_lt low,Nat.add_zero]
      rw [hsplit]
      exact h

theorem cumulative_prefix (x q : ℕ) (hq : q≤8192) :
    (if q=0 then 0 else (cumulative x >>> (32*(q-1)))%4294967296) =
    (packedPop 5 8192 x)%2^(32*q)%4294967295 := by
  cases q with
  | zero => simp [Nat.mod_one]
  | succ q =>
    let f := sums (bits x) 5
    have hf (i : ℕ) : f i≤32 := sums_bound (fun j => Bool.toNat_le _) 5 i
    have hbound (j : ℕ) (hj : j<8192) : (∑ i ∈ range (j+1),f i)<4294967296 :=
      (sum_bound hf (j+1)).trans_lt (by omega)
    rw [if_neg (by omega),Nat.add_one_sub_one,cumulative_eq,pack_digit (by omega) hbound,
      bank_prefix x hq,packedPop_eq]
    have hm := pack_mod (q+1) f
    change (pack 32 (q+1) f)%4294967295 = (∑ i ∈ range (q+1),f i)%4294967295 at hm
    rw [Nat.mod_eq_of_lt ((sum_bound hf (q+1)).trans_lt (by omega))] at hm
    exact hm.symm

private theorem pop32_eq {v : ℕ} (hv : v<4294967296) : pop32 v = fastCount 1 v := by
  have hb : packedPop 5 1 v < 4294967295 := by
    rw [packedPop_eq]
    simpa only [pack,Nat.zero_add,Nat.mul_zero] using
      ((sums_bound (f := bits v) (fun j => Bool.toNat_le _) 5 0).trans_lt
        (show 2^5<4294967295 by decide))
  rw [fastCount,Nat.mod_eq_of_lt hb]
  norm_num [pop32,packedPop,step,extract,mask,Nat.mod_eq_of_lt hv]

private theorem tail_eq (x q r : ℕ) (hr : r<32) :
    pop32 ((x >>> (32*q)) &&& (2^r-1)) =
    ∑ i ∈ range r, bits ((x >>> (32*q))%4294967296) i := by
  let v := x >>> (32*q)
  have h32 : 2^r ≤ 4294967296 := Nat.pow_le_pow_right (by decide : 0<2) (show r≤32 by omega)
  rw [Nat.and_two_pow_sub_one_eq_mod,pop32_eq ((Nat.mod_lt _ (by positivity)).trans_le h32),
    fastCount_eq _ _ (by decide),bits_card]
  change ((range 32).filter (fun i => (v%2^r).testBit i)).card =
    ((range r).filter (fun i => (v%2^32).testBit i)).card
  congr 1
  ext i
  by_cases hi : i < r
  · have hi' : i < 32 := by omega
    simp [Nat.testBit_mod_two_pow,hi,hi']
    change v.testBit i = (v % 2^32).testBit i
    rw [Nat.testBit_mod_two_pow]
    simp [hi']
  · simp [Nat.testBit_mod_two_pow,hi]

theorem lookup_eq (x k : ℕ) (hk : k ≤ 262144) :
    lookup (cumulative x) x k = wordCount 14 (x%2^k) := by
  rw [← prefix_sound x k hk]
  unfold lookup prefixFromBank
  dsimp only
  rw [cumulative_prefix x _ (by omega),tail_eq x _ _ (Nat.mod_lt _ (by decide))]

end OrdinaryRank
end

section
namespace OrdinaryWeighted
open OrdinaryPrefix OrdinaryRank SunPrimeNumeric

theorem first_rank {k : ℕ} (hk : k ≤ 4096) :
    wordCount 14 (firstMask % 2^k) = wordCount 8 (firstMask % 2^k) := by
  rw [wordCount_eq _ _ (by decide), wordCount_eq _ _ (by decide)]
  apply congrArg Finset.card
  ext j
  simp only [Finset.mem_filter, Finset.mem_range, Nat.testBit_mod_two_pow, Bool.and_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro ⟨_, hs, hb⟩
    exact ⟨show j < 4096 by omega, hs, hb⟩
  · rintro ⟨_, hs, hb⟩
    exact ⟨show j < 262144 by omega, hs, hb⟩

def fastAt (origin base bank bits smallBank : ℕ) (v : ℕ) : ℕ :=
  if v ≤ 64 then Nat.primeCounting v
  else if v ≤ 4096 then 18 + lookup smallBank firstMask (v-64)
  else base + lookup bank bits (v-origin)

theorem fastAt_eq {i v : ℕ} (hi : i < 27)
    (hv : 4096 < v → edge i ≤ v ∧ v ≤ edge i + width) :
    fastAt (edge i) boundaries[i]! (cumulative (primeMask i)) (primeMask i) (cumulative firstMask) v =
      Nat.primeCounting v := by
  unfold fastAt
  split_ifs with h small
  · rfl
  · rw [lookup_eq _ _ (by omega), first_rank (by omega), ← first_correct v (by omega) small]
  · obtain ⟨lo,hu⟩ := hv (by omega)
    have bound : v - edge i ≤ width := by omega
    rw [lookup_eq _ _ bound, boundaries_checked ⟨i, by omega⟩, bases_correct _ (by omega),
      ← rank_at hi bound, Nat.add_sub_of_le lo]

def fastScore (i : ℕ) (qs : List (ℕ × ℤ)) : ℤ :=
  let bits := primeMask i
  let bank := cumulative bits
  let smallBank := cumulative firstMask
  let b := boundaries[i]!
  (qs.map fun q => q.2 * (fastAt (edge i) b bank bits smallBank q.1 : ℤ)).sum

theorem fastScore_eq {i : ℕ} (hi : i < 27) (qs : List (ℕ × ℤ))
    (hv : ∀ q ∈ qs, 4096 < q.1 → edge i ≤ q.1 ∧ q.1 ≤ edge i + width) :
    fastScore i qs = score qs := by
  unfold fastScore score
  apply congrArg List.sum
  apply List.map_congr_left
  intro q hq
  rw [fastAt_eq hi (hv q hq)]

end OrdinaryWeighted
end

section
namespace OrdinaryDirect
open OrdinaryPrimeCount OrdinaryWeighted OrdinaryPrefix

/-- Check the query range while evaluating each prime's contribution to the sum. -/
def run (x b : ℕ) : List ℕ → Option ℤ
  | [] => some 0
  | p :: ps =>
    match run x b ps with
    | none => none
    | some s =>
      let qs := rowEasyQueries x b b p
      if qs.all (fun q => decide (q.1 ≤ 266240)) then
        some (rowEasyConstant x b b p + fastScore 0 qs + s)
      else none

theorem run_sound {x b : ℕ} (hb : b ≤ 2700) (ps : List ℕ) {value : ℤ}
    (h : run x b ps = some value) : (ps.map (easyRow x b b)).sum = value := by
  induction ps generalizing value with
  | nil => simpa [run] using h
  | cons p ps ih =>
    cases hr : run x b ps with
    | none => simp [run,hr] at h
    | some s =>
      let qs := rowEasyQueries x b b p
      rw [run,hr] at h
      change (if qs.all (fun q => decide (q.1 ≤ 266240)) then
        some (rowEasyConstant x b b p + fastScore 0 qs + s) else none) = some value at h
      by_cases hh : qs.all (fun q => decide (q.1 ≤ 266240)) = true
      · have hm : fastScore 0 qs = score qs := by
          apply fastScore_eq (by decide)
          intro q hq hqlo
          have upper := of_decide_eq_true (List.all_eq_true.mp hh _ hq)
          change 4096 ≤ q.1 ∧ q.1 ≤ 266240
          exact ⟨by omega,upper⟩
        have hw : weighFront qs primeWeight = score qs := by
          simp [weighFront,score,primeWeight_eq]
        rw [if_pos hh,Option.some.injEq,hm] at h
        rw [List.map_cons,List.sum_cons,row_easy_value hb,ih hr]
        change rowEasyConstant x b b p + weighFront qs primeWeight + s = value
        rwa [hw]
      · rw [if_neg hh] at h
        contradiction

theorem complete {x b : ℕ} (hb : b ≤ 2700) (ha : 17 ≤ b) {value : ℤ}
    (h : run x b (fastStages 17 b) = some value) : easyTotal x b 17 b = value := by
  rw [easyTotal, ← stage_sum _ ha, fastStages_eq hb]
  exact run_sound hb _ h

end OrdinaryDirect
end

section
namespace OrdinaryDirect
open OrdinaryPrimeCount

abbrev Piece := List ℕ × ℤ

theorem sum_pieces {x b : ℕ} (hb : b ≤ 2700) (pieces : List Piece)
    (cert : ∀ v ∈ pieces, run x b v.1 = some v.2) :
    ((pieces.flatMap Prod.fst).map (easyRow x b b)).sum = (pieces.map Prod.snd).sum := by
  induction pieces with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons]
    rw [run_sound hb _ (cert v (.head _)),ih (fun w hw => cert w (.tail _ hw))]

theorem total_pieces {x b : ℕ} (hb : b ≤ 2700) (ha : 17 ≤ b) (pieces : List Piece)
    (partition : pieces.flatMap Prod.fst = fastStages 17 b)
    (checks : ∀ i : Fin pieces.length, run x b (pieces[i.val]'i.isLt).1 = some (pieces[i.val]'i.isLt).2)
    {value : ℤ} (expected : (pieces.map Prod.snd).sum = value) :
    easyTotal x b 17 b = value := by
  rw [easyTotal, ← stage_sum _ ha, fastStages_eq hb, ← partition, ← expected]
  apply sum_pieces hb
  intro v hv
  obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp hv
  subst v
  exact checks ⟨i,hi⟩

end OrdinaryDirect
end

section
namespace A247603Certificate
open OrdinaryDirect OrdinaryPrimeCount

private def pieces23 : List Piece := [
  ([571, 569, 563, 557, 547, 541, 523, 521, 509, 503, 499, 491], 1591),
  ([487, 479, 467, 463, 461, 457, 449, 443, 439, 433, 431, 421], 12158),
  ([419, 409, 401, 397, 389, 383, 379, 373, 367, 359, 353, 349], 36697),
  ([347, 337, 331, 317, 313, 311, 307, 293, 283, 281, 277, 271], 85203),
  ([269, 263, 257, 251, 241, 239, 233, 229, 227, 223, 211, 199], 173418),
  ([197, 193, 191, 181, 179, 173, 167, 163, 157, 151, 149, 139], 350235),
  ([137, 131, 127, 113, 109, 107, 103, 101, 97, 89, 83, 79], 499472),
  ([73, 71, 67, 61, 59, 53, 47, 43, 41, 37, 31, 29], 12586),
  ([23, 19], 0)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
def easy_23 : easyTotal 187021165 571 17 571 = 1171360 := by
  apply total_pieces (by decide) (by decide) pieces23 (by decide +kernel) _ (by decide)
  intro i
  fin_cases i <;> decide +kernel

end A247603Certificate
end

section
namespace OrdinaryPrimeCount
open Finset SunPrimeNumeric
theorem listProduct_coprime (ps : List ℕ) (hs : ∀ p ∈ ps, p.Prime) (n : ℕ) :
    ps.prod.Coprime n ↔ ∀ p ∈ ps, ¬p ∣ n := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.prod_cons, Nat.coprime_mul_iff_left, (hs p (.head _)).coprime_iff_not_dvd,
      ih (fun q h => hs q (.tail _ h))]
    simp

theorem rough_succ (w : ℕ → ℤ) (d n : ℕ) :
    roughSum w d (n+1) = roughSum w d n + if d.Coprime (n+1) then w (n+1) else 0 := by
  have h : insert (n+1) (Icc 1 n) = Icc 1 (n+1) := by
    apply insert_Icc_right_eq_Icc_succ
    exact Nat.succ_le_succ (Nat.zero_le _)
  simp only [roughSum, roughNumbers, ← h, filter_insert]
  split_ifs
  · rw [sum_insert (by simp), add_comm]
  · simp

def packedWeight (w : ℕ → ℤ) (start width bits : ℕ) : ℤ :=
  ∑ j ∈ range width, if bits.testBit j then w (start+j) else 0

theorem mask_rough_sum (w : ℕ → ℤ) (ps : List ℕ) (hs : ∀ p ∈ ps, p.Prime)
    (start width : ℕ) :
    packedWeight w (start+1) width (SunPrimePermutation.roughMask (start+1) width ps) =
      roughSum w ps.prod (start+width) - roughSum w ps.prod start := by
  unfold packedWeight
  have replace : (∑ j ∈ range width,
      if (SunPrimePermutation.roughMask (start+1) width ps).testBit j then w (start+1+j) else 0) =
      ∑ j ∈ range width, if ps.prod.Coprime (start+1+j) then w (start+1+j) else 0 := by
    apply sum_congr rfl
    intro j hj
    have h := (SunPrimePermutation.roughMask_bit (start+1) width j (mem_range.mp hj) ps (fun p hp => (hs p hp).pos)).trans
      (listProduct_coprime ps hs _).symm
    by_cases hc : ps.prod.Coprime (start+1+j)
    · rw [if_pos (h.mpr hc), if_pos hc]
    · rw [if_neg (mt h.mp hc), if_neg hc]
  rw [replace]
  clear replace
  induction width with
  | zero => simp
  | succ width ih =>
    rw [sum_range_succ, ih, show start+(width+1) = (start+width)+1 by omega, rough_succ]
    rw [show start+1+width = start+width+1 by omega]
    omega


def rankBits (t mask k : ℕ) : ℤ := wordCount t (mask % 2^k)

theorem rankBits_sum (t start mask k : ℕ) (hk : k ≤ 16*2^t) (ht : 2^t < 65535) :
    rankBits t mask k = packedWeight (fun _ => 1) start k mask := by
  rw [rankBits, wordCount_eq _ _ ht]
  unfold packedWeight
  rw [Finset.sum_boole]
  congr 2
  ext i
  simp only [mem_filter,mem_range,Nat.testBit_mod_two_pow,
    Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨fun h => ⟨h.2.1,h.2.2⟩, fun h => ⟨h.1.trans_le hk,h.1,h.2⟩⟩

theorem rankBits_rough (t s k : ℕ) (ds : List ℕ) (hd : ∀ q ∈ ds, q.Prime)
    (hk : k ≤ 16*2^t) (ht : 2^t < 65535) :
    rankBits t (SunPrimePermutation.roughMask (s+1) (16*2^t) ds) k =
      roughSum (fun _ => 1) ds.prod (s+k) - roughSum (fun _ => 1) ds.prod s := by
  rw [rankBits_sum t (s+1) _ k hk ht, ←mask_rough_sum (fun _ => 1) ds hd s k]
  unfold packedWeight
  apply sum_congr rfl
  intro j hj
  have h := mem_range.mp hj
  have hp := fun q hq => (hd q hq).pos
  have e := (SunPrimePermutation.roughMask_bit (s+1) _ j (h.trans_le hk) ds hp).trans
    (SunPrimePermutation.roughMask_bit (s+1) k j h ds hp).symm
  by_cases hbit : (SunPrimePermutation.roughMask (s+1) k ds).testBit j
  · rw [if_pos hbit,if_pos (e.mpr hbit)]
  · rw [if_neg hbit,if_neg (mt e.mp hbit)]

def cell (t s : ℕ) (ds : List ℕ) (base : ℤ) (qs : List (ℕ × ℤ)) : ℤ × ℤ :=
  let w := 16*2^t
  let m := SunPrimePermutation.roughMask (s+1) w ds
  let val := fun k => base + rankBits t m k
  (val w,(qs.map (fun z => z.2*val z.1)).sum)

theorem cell_eq (t s cut : ℕ) (ds : List ℕ) (base : ℤ) (qs : List (ℕ × ℤ))
    (hd : ∀ q ∈ ds, q.Prime) (hprod : ds.prod = primorial cut)
    (hbase : phi cut s = base) (ht : 2^t < 65535)
    (hq : ∀ z ∈ qs, z.1 ≤ 16*2^t) :
    cell t s ds base qs = (phi cut (s+16*2^t),
      (qs.map (fun z => z.2*phi cut (s+z.1))).sum) := by
  have he (k : ℕ) (hk : k ≤ 16*2^t) :
      base + rankBits t (SunPrimePermutation.roughMask (s+1) (16*2^t) ds) k = phi cut (s+k) := by
    rw [rankBits_rough _ _ _ _ hd hk ht,hprod,←hbase,phi_eq,phi_eq]
    omega
  unfold cell
  dsimp only
  congr 1
  · exact he _ (le_refl _)
  · apply congrArg List.sum
    apply List.map_congr_left
    intro r hr
    rw [he _ (hq r hr)]
end OrdinaryPrimeCount
end

section
namespace OrdinaryPrimeCount
open Finset
def evalPairs (cut : ℕ) (xs : List (ℕ × ℤ)) : ℤ :=
  (xs.map (fun z => z.2 * phi cut z.1)).sum

def Span (cut lo hi : ℕ) (base stop : ℤ) (xs : List (ℕ × ℤ)) (total : ℤ) : Prop :=
  phi cut lo = base → phi cut hi = stop ∧ evalPairs cut xs = total

theorem segment {cut t s : ℕ} {ds : List ℕ} {base stop total : ℤ} {xs : List (ℕ × ℤ)}
    (hd : ∀ q ∈ ds, q.Prime) (hprod : ds.prod = primorial cut) (ht : 2^t < 65535)
    (hxs : ∀ z ∈ xs, s < z.1 ∧ z.1 ≤ s+16*2^t)
    (hnum : cell t s ds base (xs.map (fun z => (z.1-s,z.2))) = (stop,total)) :
    Span cut s (s+16*2^t) base stop xs total := by
  intro hbase
  have hoff : ∀ z ∈ xs.map (fun z => (z.1-s,z.2)), z.1 ≤ 16*2^t := by
    intro z hz
    obtain ⟨y,hy,rfl⟩:=List.mem_map.mp hz
    have h :=hxs y hy
    dsimp only
    omega
  have he := cell_eq t s cut ds base _ hd hprod hbase ht hoff
  rw [hnum] at he
  have he' : ((xs.map (fun z => (z.1-s,z.2))).map
      (fun z => z.2 * phi cut (s+z.1))).sum = evalPairs cut xs := by
    unfold evalPairs
    rw [List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro z hz
    dsimp only [Function.comp_apply]
    rw [Nat.add_sub_of_le (hxs z hz).1.le]
  rw [he'] at he
  exact ⟨(congrArg Prod.fst he).symm,(congrArg Prod.snd he).symm⟩

theorem span_join {cut s m e : ℕ} {a b c h k : ℤ} {xs ys : List (ℕ × ℤ)}
    (left : Span cut s m a b xs h) (right : Span cut m e b c ys k) :
    Span cut s e a c (xs++ys) (h+k) := by
  intro ha
  obtain ⟨hb,hx⟩ := left ha
  obtain ⟨hc,hy⟩ := right hb
  exact ⟨hc,by unfold evalPairs at *; simp [hx,hy]⟩

theorem phi_zero (cut : ℕ) : phi cut 0 = 0 := by
  rw [phi_eq]
  simp [roughSum,roughNumbers]

theorem eval_of_span {cut stop : ℕ} {last value : ℤ} {xs : List (ℕ × ℤ)}
    (h : Span cut 0 stop 0 last xs value) : evalPairs cut xs = value :=
  (h (phi_zero _)).2

theorem hardRow_of_perm {x cut b p : ℕ} {xs : List (ℕ × ℤ)} {total : ℤ}
    (he : ((rowTerms cut b p).filter (fun dc => decide (p^2 ≤ x/dc.1)) |>.map
      (fun dc => (x/dc.1,dc.2))).Perm xs)
    (hf : evalPairs (p-1) xs = total) : hardRow x cut b p = total := by
  rw [← hf]
  unfold hardRow weighFront evalPairs
  have hz := (he.map (fun z => z.2*phi (p-1) z.1)).sum_eq
  simpa [List.map_map,Function.comp_def] using hz

def smallPrime (n : ℕ) : Bool :=
  if n ≤ 30 then decide n.Prime else n.gcd (Nat.factorial 30) == 1

theorem smallPrime_iff (n : ℕ) (h : n ≤ 900) : smallPrime n = true ↔ n.Prime := by
  unfold smallPrime
  split
  · simp
  · rename_i hn
    rw [beq_iff_eq]
    constructor
    · intro hg
      by_contra hc
      have pr := Nat.minFac_prime (by omega : n ≠ 1)
      have hs := Nat.minFac_sq_le_self (by omega : 0 < n) hc
      have h30 : n.minFac ≤ 30 := by
        by_contra! he
        have z := Nat.pow_le_pow_left (show 31 ≤ n.minFac by omega) 2
        norm_num at z
        omega
      have hd := Nat.dvd_gcd (Nat.minFac_dvd n) (Nat.dvd_factorial pr.pos h30)
      rw [hg] at hd
      exact pr.not_dvd_one hd
    · intro hp
      exact (hp.coprime_factorial_of_lt (by omega : 30 < n)).gcd_eq_one

def trialList (cut : ℕ) := (List.range (cut+1)).filter smallPrime

theorem trial_spec (cut : ℕ) (hc : cut ≤ 900) :
    (∀ q ∈ trialList cut, q.Prime) ∧ (trialList cut).prod = primorial cut := by
  have mem (q : ℕ) : q ∈ trialList cut ↔ q ∈ Nat.primesLE cut := by
    simp only [trialList,List.mem_filter,List.mem_range,Nat.mem_primesLE]
    constructor
    · rintro ⟨hl,hp⟩
      exact ⟨by omega,(smallPrime_iff q (by omega)).mp hp⟩
    · rintro ⟨hl,hp⟩
      exact ⟨by omega,(smallPrime_iff q (by omega)).mpr hp⟩
  constructor
  · intro q hq
    exact (Nat.mem_primesLE.mp ((mem q).mp hq)).2
  · have he : (trialList cut).toFinset = Nat.primesLE cut := by ext q; simpa using mem q
    have hnod : (trialList cut).Nodup := List.Nodup.filter _ List.nodup_range
    have hx := List.prod_toFinset id hnod
    rw [he] at hx
    rw [primorial_eq_prod_primesLE]
    simpa using hx.symm


end OrdinaryPrimeCount
end

section
namespace OrdinaryPrimeCount
open Finset

def slice (xs : List (ℕ × ℤ)) (s e : ℕ) :=
  xs.filter fun z => decide (s < z.1 ∧ z.1 ≤ e)

lemma eval_slice_join (cut s m e : ℕ) (hs : s ≤ m) (he : m ≤ e)
    (xs : List (ℕ × ℤ)) :
    evalPairs cut (slice xs s e) = evalPairs cut (slice xs s m) + evalPairs cut (slice xs m e) := by
  induction xs with
  | nil => simp [slice, evalPairs]
  | cons z zs ih =>
    by_cases hsm : s < z.1 ∧ z.1 ≤ m
    · have hse : s < z.1 ∧ z.1 ≤ e := by omega
      have hme : ¬ (m < z.1 ∧ z.1 ≤ e) := by omega
      simp only [slice,List.filter_cons,decide_eq_true hsm,decide_eq_true hse,
        decide_eq_false hme,Bool.false_eq_true,ite_true,ite_false,evalPairs,List.map_cons,List.sum_cons] at ih ⊢
      linear_combination ih
    · by_cases hme : m < z.1 ∧ z.1 ≤ e
      · have hse : s < z.1 ∧ z.1 ≤ e := by omega
        simp only [slice,List.filter_cons,decide_eq_false hsm,decide_eq_true hse,
          decide_eq_true hme,Bool.false_eq_true,ite_true,ite_false,evalPairs,List.map_cons,List.sum_cons] at ih ⊢
        linear_combination ih
      · have hse : ¬ (s < z.1 ∧ z.1 ≤ e) := by omega
        simpa [slice,hsm,hme,hse,evalPairs] using ih

def queryOffsets (xs : List (ℕ × ℤ)) (s w : ℕ) :=
  (slice xs s (s+w)).map (fun z => (z.1-s,z.2))

def checkRun (t : ℕ) (ds : List ℕ) (xs : List (ℕ × ℤ)) :
    ℕ → ℤ → List (ℤ × ℤ) → Bool
  | _, _, [] => true
  | s, base, c :: cs =>
    (cell t s ds base (queryOffsets xs s (16*2^t)) == c) &&
      checkRun t ds xs (s+16*2^t) c.1 cs

def lastValue (base : ℤ) : List (ℤ × ℤ) → ℤ
  | [] => base
  | c :: cs => lastValue c.1 cs

def totalValue (cs : List (ℤ × ℤ)) : ℤ := (cs.map Prod.snd).sum

lemma checked_cell {cut t s : ℕ} {ds : List ℕ} {xs : List (ℕ × ℤ)}
    {base stop total : ℤ} (hd : ∀ q ∈ ds, q.Prime) (hprod : ds.prod = primorial cut)
    (ht : 2^t < 65535) (hb : phi cut s = base)
    (hc : cell t s ds base (queryOffsets xs s (16*2^t)) = (stop,total)) :
    phi cut (s+16*2^t) = stop ∧ evalPairs cut (slice xs s (s+16*2^t)) = total := by
  have hq : ∀ z ∈ queryOffsets xs s (16*2^t), z.1 ≤ 16*2^t := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
    have hh := (List.mem_filter.mp hy).2
    simp only [decide_eq_true_eq] at hh
    dsimp only
    omega
  have h := cell_eq t s cut ds base _ hd hprod hb ht hq
  rw [hc] at h
  have he : ((queryOffsets xs s (16*2^t)).map (fun z => z.2*phi cut (s+z.1))).sum =
      evalPairs cut (slice xs s (s+16*2^t)) := by
    unfold queryOffsets evalPairs
    rw [List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro z hz
    have hh := (List.mem_filter.mp hz).2
    simp only [decide_eq_true_eq] at hh
    simp only [Function.comp_apply, Nat.add_sub_of_le hh.1.le]
  rw [he] at h
  exact ⟨(congrArg Prod.fst h).symm,(congrArg Prod.snd h).symm⟩

lemma checked_run {cut t s : ℕ} {ds : List ℕ} {xs : List (ℕ × ℤ)}
    {base : ℤ} {cs : List (ℤ × ℤ)} (hd : ∀ q ∈ ds, q.Prime)
    (hprod : ds.prod = primorial cut) (ht : 2^t < 65535)
    (hb : phi cut s = base) (hc : checkRun t ds xs s base cs = true) :
    phi cut (s+cs.length*(16*2^t)) = lastValue base cs ∧
      evalPairs cut (slice xs s (s+cs.length*(16*2^t))) = totalValue cs := by
  induction cs generalizing s base with
  | nil =>
    have he : slice xs s s = [] := by simp [slice]
    simpa [lastValue,totalValue,he,evalPairs] using hb
  | cons c cs ih =>
    simp only [checkRun,Bool.and_eq_true] at hc
    have hh := hc
    have hcell : cell t s ds base (queryOffsets xs s (16*2^t)) = c := by
      exact beq_iff_eq.mp hh.1
    obtain ⟨hb', hv⟩ := checked_cell hd hprod ht hb hcell
    obtain ⟨hb'',hv'⟩ := ih hb' hh.2
    have hj := eval_slice_join cut s (s+16*2^t) (s+(c::cs).length*(16*2^t))
      (by omega) (by simp) xs
    have he : s+(c::cs).length*(16*2^t) = s+16*2^t+cs.length*(16*2^t) := by simp; ring
    rw [he] at hj ⊢
    rw [hj, hv, hv']
    exact ⟨hb'', by simp [totalValue]⟩

end OrdinaryPrimeCount
end

section
namespace OrdinaryHardData
open OrdinaryPrimeCount

def unpack (len data : ℕ) : List (ℕ × ℤ) :=
  (List.range len).map fun i =>
    let z := (data >>> (24*i)) % 16777216
    (z/2, if z%2=0 then 1 else -1)

def qs23_113 : List (ℕ × ℤ) := unpack 1 0x65ce
def trace23_113 : List (ℤ × ℤ) := [(30070, 1524)]
def qs23_109 : List (ℕ × ℤ) := unpack 5 0x769e00698c0066520061d800606e
def trace23_109 : List (ℤ × ℤ) := [(30400, 7782)]
def qs23_107 : List (ℕ × ℤ) := unpack 8 0x7d460078d6006b8400683c0063ac00623c005ba4005a6e
def trace23_107 : List (ℤ × ℤ) := [(30737, 12560)]
def qs23_103 : List (ℕ × ℤ) := unpack 12 0x8492008224007d88006fb2006c4800678a00660c005f34005df0005a5a0057060054f0
def trace23_103 : List (ℤ × ℤ) := [(31084, 19032)]
def qs23_101 : List (ℕ × ℤ) := unpack 16 0x8c720087320084b80080040071e8006e6e006998006812006116005fcc005c240058c000569e00539e0050d0004fec
def trace23_101 : List (ℤ × ℤ) := [(31438, 25347)]
def qs23_97 : List (ℕ × ℤ) := unpack 21 0x952200923c008cc6008a3000854c00769a0072fa006df2006c5c0065160063c0005ff0005c68005a32005710005426005338004edc004e0a004c76004bb0
def trace23_97 : List (ℤ × ℤ) := [(31808, 33550)]
def qs23_89 : List (ℕ × ℤ) := unpack 32 0xa93e00a28a009f6200996c00969c009148008144007d500077d400761a006e2e006cb80068900064b600624e005ee4005bb6005ab20055f200550e00535400527e004dce00499e0048520047b00046740044b000441e004166003fe0003e6a
def trace23_89 : List (ℤ × ℤ) := [(32210, 50235)]
def qs23_83 : List (ℕ × ℤ) := unpack 43 0xc5ca00b57a00ae4a00aae800a48400a180009bc8008a9c00866000807e007ea4007624007494007020006bfe0069680065c0006258006140005c2a005b3400595a00587400536c004ef0004d8c004cde004b8c0049a600490a00462200447e0042ee0041700040f4003f8c003ea4003e34003c1400395600389a00383c003788
def trace23_83 : List (ℤ × ℤ) := [(32635, 66997)]
def qs23_79 : List (ℕ × ℤ) := unpack 53 0xded400cfce00beaa00b71e00b39000acd800a9ac00a3ac0091a0008d2e0086fe00850e007c20007a7a0075cc007176006ebe006ae800675200662e0060d4005fd4005de2005cf00057a60052ee0051780050c2004f60004d62004cbe0049ae0047f60046520044c000443e0042c40041d000415a003f1e003c3e003b78003b16003a580037e00036e000354c0034fe0034640033840032640031940030cc
def trace23_79 : List (ℤ × ℤ) := [(33081, 82192)]
def qs23_73 : List (ℕ × ℤ) := unpack 71 0xfd5a00f12400e0e200ce5600c62a00c25200bb0e00b79e00b11e009d980098c8009218008ffe00865400848c007f7c007aca0077d80073b0006fd0006e940068ca0067b4006598006494005eda0059c000582c0057660055e60053be00530c004fbc004de0004c1a004a660049da00484000473a0046b800444e00413200405a003ff2003f22003c76003b640039ae0039580038b20037c00036880035a80034ce00344200337200326a0031e80030ee002fc4002f8a002e70002e38002d96002d2e002c92002bca002b6a002b3a002ada0029c8
def trace23_73 : List (ℤ × ℤ) := [(33564, 107059)]
def qs23_71 : List (ℕ × ℤ) := unpack 78 0x119e601047e00f7f000e73800d42600cbc000c7ca00c05200bccc00b61c00a208009d1600963600940c008a1c008848008312007e40007b3a0076f40072f60071b2006bbe006aa0006876006768006186005c48005aa60059dc00585200561a0055620051fc005012004e3e004c80004bee004a4a00493c0048b600463c00430800422a0041be0040ea003e2c003d10003b4e003af6003a4c00395200381200372a00364c0035ba0034e60033d600335000325000311c0030e0002fbe002f86002ee0002e74002dd4002d06002ca2002c72002c10002af6002a400029e800293c0028e800286e00277e
def trace23_71 : List (ℤ × ℤ) := [(34061, 120180)]
def qs23_67 : List (ℕ × ℤ) := unpack 86 0x13324012aba01140a0106bc00f50600e0d000d7ea00d3b800cbce00c81000c0fc00abb600a678009f2c009ce200925a00906a008ae60085c8008294007e0e0079d400787a00722c0070fe006eb2006d9400675a0061ca006010005f3a005d98005b3e005a7c0056e00054da0052ea005110005078004eba004d9a004d0e004a6c00470800461e0045ac0044ca0041e20040b4003ed8003e7c003dc6003cbe003b6a003a7600398a0038f000380e0036ee00366000355000340a0033cc00329800325c0031ac00313a003090002fb8002f4e002f18002eb2002d86002cc6002c6a002bb2002b5a002ad80029da0029b200284e0027de0027260026bc002652002630
def trace23_67 : List (ℤ × ℤ) := [(34585, 139016)]
def qs23_61 : List (ℕ × ℤ) := unpack 87 0x1658001515a01481c012f32012094010d2000f6ee00ed2600e88c00dfda00dbbe00d3f800bc9a00b6d600aed400ac5000a0c0009ea00098900092f2008f6c008a740085d0008454007d66007c1a00799600785c007184006b680069840068980066cc006438006362005f6c005d32005b1200590a00586200567800553c0054a20051be004e04004d04004c86004b8e00485c0047120045060044a00043da0042b8004144004036003f32003e8a003d92003c54003bba003a9000392a0038e400379200375000368e0036100035580034680033f40033ba00334a00320000312e0030c8003000002f9e002f0e002df8002dcc002c46002bc8002b00002a8a002a180029f2
def trace23_61 : List (ℤ × ℤ) := [(35161, 161524)]
def qs23_59 : List (ℕ × ℤ) := unpack 88 0x195f801719e015cca01533c013978012a5c01164000ff4c00f53000f06e00e77000e33200db2600c2fe00bd0a00b4c200b22800a63400a400009dbc0097ec00944a008f24008a580088d00081a8008050007db4007c7000755c006f0c006d18006c24006a4800679c0066c00062a800605c005e28005c0e005b600059660058200057800054840050aa004fa0004f1e004e1e004ad000497c00475e0046f40046260044fa00437a0042640041560040a8003fa8003e60003dc0003c8c003b1a003ad20039740039300038680037e60037260036300035b800357c0035060033b20032d800326e0031a000313a0030a6002f88002f58002dc6002d44002c74002bfc002b84002b5e
def trace23_59 : List (ℤ × ℤ) := [(35757, 177229)]
def qs23_53 : List (ℕ × ℤ) := unpack 89 0x1d34001c3ee019b760184480179a4015cf6014c240135c0011c340110f2010ba60101a400fcea00f3f600d91200d27000c93800c65400b90400b69000af9600a92000a512009f5a009a0200984e009054008ed6008bf0008a880082a6007b9e007970007862007650007358007262006dd4006b440068d200667a0065ba00638400621a006168005e160059cc0058a40058120056f60053480051cc004f72004efc004e18004cca004b1c0049e80048bc0047fa0046de0045700044be0043660041ca00417a003ff6003faa003ecc003e3a003d66003c52003bcc003b8a003b0800398c00389a00382400373e0036ce0036280034e80034b60032f400326600317e0030f6003072003046
def trace23_53 : List (ℤ × ℤ) := [(36428, 210069)]
def qs23_47 : List (ℕ × ℤ) := unpack 90 0x24a8c020ee601fda001cffc01b5d801a9da01898201768a015d4a01407c0133ca012dd0012288011d3401131a00f4c800ed4e00e2ea00dfa600d0a200cde000c60200beb800ba2600b3b200adac00abc000a2c200a112009dcc009c36009354008b660088f20087c000856a0082120080fe007bda0078f60076320073900072b600703a006ea0006dd8006a180065420063f4006352006210005dea005c3e0059960059120058100056980054b400535800520600512a004fea004e4e004d86004c02004a300049d60048200047ca0046d000462c00453c00440600436e0043240042900040e6003fd4003f50003e4c003dcc003d12003baa003b700039760038d40037ce0037360036a2003670
def trace23_47 : List (ℤ × ℤ) := [(37202, 253642)]
def qs23_43 : List (ℕ × ℤ) := unpack 91 0x2d2f402811c023fea022d0801fb2601de9401d17601ae1c019962017dc8015e4c01506c0149e4013d8e0137bc012cb2010b8c01036000f80400f47400e40c00e10600d86c00d07600cb7600c46800bdd200bbba00b1e600b00e00ac7a00aabe00a10800985e0095b00094600091d4008e2c008cfe008760008436008132007e50007d62007aaa0078ec0078100073f8006eae006d40006c8e006b300066a60064d40061ec00615c006042005ea6005c96005b180059a60058b60057580055960054bc0053140051180050b4004ed6004e78004d66004cb2004bac004a5a0049b40049620048c20046f00045c400453400441800438c0042c00041380040f8003ece003e1e003d00003c5a003bb6003b82
def trace23_43 : List (ℤ × ℤ) := [(38070, 298230)]
def qs23_41 : List (ℕ × ℤ) := unpack 92 0x33cc202f63a02a062025c020248340213e201f5ec01e82c01c31801ad5a019068016f620160d60159fc014d0c0146f0013b5e01189a01100801041e01006000ef2c00ec0000e2fc00daa000d56400cdfe00c71600c4e200ba9400b8a400b4e400b31400a8e4009fce009cfc009b9e0098f200951a0093de008dfa008aa800878000847a0083800080a6007ed2007dec0079a00074140072960071da00706a006ba80069be0066b200661c0064f400634400611a005f8a005e06005d0a005b9c0059c20058de00572000550c0054a40052ae00524c00512c005070004f5e004dfa004d4c004cf8004c4e004a6400492c00489400476a0046d80046020044660044220041de004126003ffa003f4c003ea0003e68
def trace23_41 : List (ℤ × ℤ) := [(39007, 337145)]
def qs23_37 : List (ℕ × ℤ) := unpack 93 0x3c32603965a03483202e914029d4e02875c024d64022c2e021cf201f3dc01dbc601bbb201971a0186fa017f6401710e016a48015d760136f0012d7001203e011c1801090601058400fb8600f24200ec7600e44200dc9c00da2c00cec000cc9a00c87400c67000bb2600b11400adf600ac7000a97a00a53a00a3da009d520099a60096260092cc0091b6008e8e008c86008b880086c60080a0007ef8007e28007c9200774c00752c0071cc007126006fde006dfe006b980069de00683000671a00658200637800627a00608c005e3e005dcc005b9e005b320059f20059220057f20056680055a800554a00548e00527000511600506c004f22004e80004d94004bca004b800048fe0048300046e4004624004566004528
def trace23_37 : List (ℤ × ℤ) := [(40079, 403495)]
def qs23_31 : List (ℕ × ℤ) := unpack 94 0x4f9d8047d9004481803ead003794a031eda0304a802bf760297d40285a602549c0237dc02119201e5e601d2a801c99801b87c01b06801a11801731e0167c8015808015314013c52013822012c34012126011a3a01107001074e01046600f6c400f43400ef4000ecd800df6000d35a00cfa000cdd000ca4800c53400c39000bbc600b76400b33400af3600adea00aa2600a7ba00a68a00a0dc00998600978c0096940094ae008e64008bda0087d200870c00858400834800806c007e5c007c5c007b0e0079280076b800758800733c00707c006ff4006d5a006cd8006b5c006a640068f800672200663c0065cc0064ec0062640060c6005ffe005e74005db2005c98005a76005a1e00571e00562a00549e0053b60052d400528a
def trace23_31 : List (ℤ × ℤ) := [(41406, 523847)]
def qs23_29 : List (ℕ × ℤ) := unpack 95 0x659400551b204ccd80493b0042ff803b69e0355f20339f202effa02c59e02b22c027dc0025f0402361802076801f2d601e92601d6de01ce3a01bddc018cb601809a016fc2016a76015222014da80140e8013518012db001233a01197601165a0107c801050c00ffc000fd2e00eec800e1ee00ddf200dc0200d83c00d2ce00d10e00c8ba00c40a00bf9000bb4a00b9ea00b5e200b34c00b20800abf400a41c00a20000a0f6009eee00983600958000913200905c008eba008c560089480087120084ee00838c008184007ee8007da4007b2e00783e0077ac0074e400745a0072c40071ba007036006e3e006d4a006cd0006be200692e00677400669c0064f600642a0062fa0060b4006054005d20005c1a005a7400597c00588a00583c
def trace23_29 : List (ℤ × ℤ) := [(42880, 614109)]
def qs23_23 : List (ℕ × ℤ) := unpack 96 0x88e8e08013a06b4ec060d6a05c55a05479e04ae9a0434b604116803b426037ebc03663803242002fd6002c9c6028ee80274f80268c20251b20246ce02322c01f43401e4ee01cfb001c90401aa5801a4b40194a00185ba017c64016f340162e4015ef8014c98014926014276013f3a012d12011cde0117d80115680110a40109cc01079800fd1600f72e00f18a00ec2800ea6a00e55600e21200e07800d8d000ceec00cc4200caf400c86400bfec00bc8000b71200b60600b3f600b0f400ad1800aa4e00a79c00a5dc00a34e00a004009e6a009b5200979c0096e40093640092b60090b4008f66008d7a008b000089cc00893400880600849e008270008160007f4e007e4a007cce0079ee00797600756c00742200720c0070d4006fa4006f40
def trace23_23 : List (ℤ × ℤ) := [(44831, 764390), (89668, 92808)]
def qs23_19 : List (ℕ × ℤ) := unpack 95 0x9b0a6081e6007539c06fc6006642c05aaf205176404eca8047bc2043b18041d6c03cd6a039e8203600a0318c802f96202ea9a02ceb002c18002a888025d82024b0602315002293c02041a01fd4401e9ce01d7c601cc7a01bc8201ad9c01a8dc01929e018e7201865a01826e016c740158d60152c4014fce014a0a0141c2013f16013260012b38012464011dde011bc201159e0111aa010fba01067400fa7c00f74400f5ae00f29600e85200e43000dd9c00dc5800d9d800d63400d18800ce2a00cae600c8c800c5ae00c1b400bfc400bc0400b78800b6a800b26c00b19800af2a00ad9600ab4400a84400a6ce00a61600a4aa00a08a009de6009c9e009a1a0098e2009714009398009308008e24008c94008a0e0088960087260086ac
def trace23_19 : List (ℤ × ℤ) := [(47322, 928528), (94649, 105344)]
def qs31_353 : List (ℕ × ℤ) := unpack 3 0x3f94c03e32003d31e
def trace31_353 : List (ℤ × ℤ) := [(23704, 35672)]
def qs31_349 : List (ℕ × ℤ) := unpack 6 0x416720404f603ee8803de5603cea803c47a
def trace31_349 : List (ℤ × ℤ) := [(23769, 71683)]
def qs31_347 : List (ℕ × ℤ) := unpack 8 0x4288a041c7a040ae403f45403e40c03d44603ca0a03bb14
def trace31_347 : List (ℤ × ℤ) := [(23835, 96184)]
def qs31_337 : List (ℕ × ℤ) := unpack 15 0x44e72044822043bb604299804125e04019a03f15e03e6d203d76a03c39a03b9fe03a754039102038cac037796
def trace31_337 : List (ℤ × ℤ) := [(23906, 178799)]
def qs31_331 : List (ℕ × ℤ) := unpack 20 0x483be04626e045c00044f5a043cea0425440414320403aa03f8ee03e93e03d51203cb4803b84803a18e039d240387ac038380037734036f32036372
def trace31_331 : List (ℤ × ℤ) := [(23979, 238300)]
def qs31_317 : List (ℕ × ℤ) := unpack 31 0x4cca804b6c8049400048d4a048016046cd404542204425004310c0425d804157604006603f62e03e25603ca9c03c60003af9603ab3a039e640396060389c20379e603722e036e5e0366d8035108034314033c48032f00032884031efc
def trace31_317 : List (ℤ × ℤ) := [(24058, 365503)]
def qs31_313 : List (ℕ × ℤ) := unpack 34 0x5135004dc5c04c63404a2fc049c2e048ece047b4e04624c04503e043ec204336a0422d2040d7c04032403ef0c03d70403d25803bba403b73a03aa3a03a1c2039556038546037d740379980371fa035be0034dc00346de03396a0332da03293203169003138a
def trace31_313 : List (ℤ × ℤ) := [(24140, 405037)]
def qs31_311 : List (ℕ × ℤ) := unpack 37 0x52c62051bac04e45c04ce1004aa9e04a3c40496500482ae0469840457580445c0043a540429a20414280409be03f58603dd5603d8a203c1ca03bd5803b04403a7bc039b3c038b12038332037f500377a6036168035332034c42033eba03381e032e66031ba403189a02fe3a02f5d4
def trace31_311 : List (ℤ × ℤ) := [(24224, 442486)]
def qs31_307 : List (ℕ × ℤ) := unpack 41 0x54644053da4052cb604f4ae04de1804ba2e04b33e04a59c0491ba04783a0465d204540004486e0437840421c40417360402ba03ea3a03e57603ce5203c9d203bc9003b3ee03a7420396e4038eea038afa038336036cb0035e4803574203498c0342da0339040326020322ee03083602ffb402f1ea02e9e202e204
def trace31_307 : List (ℤ × ℤ) := [(24310, 492182)]
def qs31_293 : List (ℕ × ℤ) := unpack 57 0x599380586c8057dbe056c0205314c0519a204f40204ecbc04de7404c99e04aee8049b9e0488f2047cd2046b1a04544e0449400433ca041a1c04152003fce003f82803ea4603e13803d3f203c2cc03ba7003b65203ae2e03969203877c0380200371c2036abe036070034c8603494c032d4e0324620315f0030d8603054803029202fa9002ed9202e5fc02de8e02dc1c02d4de02cdc602c92002c6d202b94c02ae6c02ac4a02a80e02a1ce
def trace31_293 : List (ℤ × ℤ) := [(24404, 665332)]
def qs31_283 : List (ℕ × ℤ) := unpack 68 0x612c405cbdc05b8c605af6a059d0e0560440547c40520d005194a050a7e04f4ee04d94404c54c04b1f804a56a049312047b780470060459ce043f38043a0e0420f2041c12040db004045203f69403e4d003dc2a03d7e603cf7803b70803a768039fca0390ea0389a8037efa036a5e036706034a0a0340ce0331da03292403209a031dcc03158203080e03003402f88202f5fa02ee7c02e72402e25202dff002d1f002c6ae02c47802c01602b99e02b34402b12c02a4e202a0e2029afa0293400289da02828402799402729c
def trace31_283 : List (ℤ × ℤ) := [(24502, 789840)]
def qs31_281 : List (ℕ × ℤ) := unpack 72 0x65528061dd405d66c05c33405b9c605a748056a10055164052a280522940513ae04fdf604e21a04cdfe04ba8604ade0049b660483a204781c0461ba0446f60441c204287804238e041512040ba203fdcc03ebea03e33403dee603d66a03bdce03ae1203a66403976a03901a03855a037096036d380350080346bc0337ac032ee603264e03237a031b20030d940305ac02fdec02fb6002f3d402ec6e02e79402e52c02d71402cbbc02c98202c51a02be9602b83002b61402a9b402a5ac029fb80297f2028e7a028716027e160277120271e6026cd202697a
def trace31_281 : List (ℤ × ℤ) := [(24602, 839685)]
def qs31_277 : List (ℕ × ℤ) := unpack 78 0x67846066c9206347005ec0005d88005cef005bc2e057e1405650c053d4005359005267205106a04f42804dfc204cc0004bf2e04ac6e0494520488a20471ee0456c404517e0437d80432da04242a041a98040c8e03fa6803f19203ed3603e49a03cba203bbac03b3e203a4b0039d4603925e037d4e0379e4035c480352d8034392033aaa0331f2032f1403269c0318de0310d80308fc03066602febe02f73c02f25002efe002e19402d61202d3d002cf5602c8ba02c23e02c01a02b38c02af7602a96c02a1880297ec02906e02874e02802e027af00275c8027264026bb80266d0026394025d38025a16
def trace31_277 : List (ℤ × ℤ) := [(24705, 911539)]
def qs31_271 : List (ℕ × ℤ) := unpack 87 0x6b564069cf20690fa06579c060d9205f9a405efdc05dcb0059d360583a0055af20553160543a4052d1e05103c04fb6204e73004da1404c6ec04ae4804a254048b20046f5c0469f8044fc0044aa8043ba40431da0423800410f40407ec04037803faaa03e12603d0d403c8e003b95603b1c203a69c039116038d98036f540365ae035612034cf803440e034120033876032a6c032238031a2e03178a030fb803080c03030403008602f1e802e62602e3d602df4402d88202d1e002cfb002c2dc02beae02b88202b07202a6a0029ef80295a2028e5a0289000283ba02804402797202746c02711e026a9e02676a025c780254e2024c08024a94024370024206023f3a023dd8
def trace31_271 : List (ℤ × ℤ) := [(24812, 1012935)]
def qs31_269 : List (ℕ × ℤ) := unpack 89 0x6e87806c22806a988069d7a0663ae06191606050205fb2a05e7d805a7e6058e1e056522055d38054da80536f80519de0504dc04f08604e35004d00404b73004ab260493c40477ce04725e0457f60452d20443b20439d6042b620418b2040f98040b1a04023e03e88803d81803d01403c06e03b8ca03ad8e0397e003945a0375de036c26035c6c035340034a46034752033e9803307203282e032016031d6c03158c030dd00308c003063c02f78402ebaa02e95602e4bc02ddec02d73e02d50a02c81e02c3e802bdb002b59002abac02a3f4029a8e029338028dd2028884028506027e260279180275c4026f36026bfe0260f6025952025066024ef00247be02465202438202421c023b38
def trace31_269 : List (ℤ × ℤ) := [(24921, 1051698)]
def qs31_263 : List (ℕ × ℤ) := unpack 99 0x71e420710d006e9a206d07006c41c0688fe063cb406282a061e18060a5605c8ee05ae900584a4057c8c056ca205556c0537aa05222c050d5e04ffdc04ec2004d2ba04c66a04ae800491e6048c58047154046c12045c9a0452840443bc04309e0427500422b80419a603ff5a03ee8c03e65803d65603ce8603c30a03acdc03a942038a1403802203700c0366ac035d7c035a7803518c034312033aa0033258032f9e03278e031fa6031a780317e60308d802fcb802fa5802f5a202eeac02e7d602e59602d85c02d40e02cdb202c56202bb4402b36002a9c202a242029cbe0297500293be028cb602878a028422027d6e027a22026eda02670a025dea025c6c02551002539c0250ba024f4c024840023eaa023bfa023aa6023800022ef0022c66022b220228a2021c72
def trace31_263 : List (ℤ × ℤ) := [(25034, 1164080)]
def qs31_257 : List (ℕ × ℤ) := unpack 109 0x773580748ce073b0a0712f206f92a06ec8c06b00e0661fa064cf60642a8062e7005eb8005d08605a5a0059d56058d0e05754e0556d80540dc052b90051dbe05098a04ef8e04e2f404ca7c04ad3604a786048be00486800476aa046c5a045d380449aa044024043b7004322804174004060c03fda603ed4603e54803d98603c2d203bf24039f3a03950e038498037afe03719a036e84036560035692034dec0345720342a8033a68033252032d04032a64031afa030e94030c2403075203003202f93402f6e602e95e02e4f602de7402d5f202cb9802c38402b9ae02b20002ac5a02a6cc02a324029bf40296a802932c028c500288f0027d66027566026c10026a88026300026184025e90025d1a0255e4024c140249540247f8024544023bfc0239620238180235880229100226a20221d8021bf802175c0215140211b4020e5e0206c002049c
def trace31_257 : List (ℤ × ℤ) := [(25152, 1278364)]
def qs31_251 : List (ℕ × ℤ) := unpack 121 0x7ce8807a0f007756207674a073e3c0723d60716ec06d8fa06890a0673860668f8065442060fbc05f41a05c82e05bfb205af060596b4057784056102054b34053d0e05285e050dc20500da04e7cc04c9d404c40204a7b404a2320491fc04876c0477ec0463e6045a26045556044bd6043048041eaa04161204054e03fd1e03f11403d9d603d61203b56403aafa039a2003904c0386ac038384037a28036afe03622403597803569c034e2a0345e2034074033dc2032dfa032148031eca0319da03128e030b6603090a02fb2e02f6ac02f00202e74e02dcb202d46e02ca5a02c27e02bcb602b70602b34802abea02a67e02a2ee029be8029874028ca2028472027ae202795202719a027016026d10026b9202642e025a220257520255ee0253280249a80247000245ae02430e0236480233cc022ee40228e00224280221d2021e5e021af40213260210f6020db6020a8002064802032a01fd0a01fb0801f80c01f70e01f22e01f13601ee58
def trace31_251 : List (ℤ × ℤ) := [(25275, 1408451)]
def qs31_241 : List (ℕ × ℤ) := unpack 140 0x8533808217607f1fa07c49c07b5ee078b2c076fb007623a0721b806ce7606b80c06ad0e06977e06501e06335806059a05fcc405eb6605d21205b196059a240583700574b2055f28054372053600051be804fcb204f6a004d92604d36a04c28804b78604a76404928804886004835e047978045cc6044a6e04417a04300404277c041af40402be03fed203dcca03d1f203c06203b62603ac2203a8d6039f18038f4e038614037d0c037a120371460368a60362fe036030034fc2034288033ff0033aca033332032bbc032948031ada031628030f3603062402fb1a02f27e02e80002dfd002d9ca02d3dc02cff602c84c02c2a602bef002b7a002b40602a7b6029f2e02953a029398028b900289fa0286d6028546027d9602731e027032026ebe026bda0261f6025f30025dd0025b14024dc8024b32024614023fd0023ae60238780234de0231500229300226e802238602202e021bca02188a02122a021012020cf6020bee0206da0205d80202da01fdf201fcfa01f82e01f73a01f46801ec1e01ea5001e96a01e7a201e4fa01e25a01dee601dc5801d9d001d0c201cff201cbf601c8d0
def trace31_241 : List (ℤ × ℤ) := [(25405, 1556731), (51508, 52312)]
def qs31_239 : List (ℕ × ℤ) := unpack 145 0x8be3a08650e0832e00802fe07d54007c672079b56077f9e07720c0730fe06dd0a06c67206bb5c06a59e065da40640a006128006099805f81405de8a05bdca05a624058f40058062056aaa054eb805412a0526da05076005014204e38804ddc004ccba04c1a204b15c049c54049216048d0804830e04661e04539e044a980438fc0430640423be040b5604076003e51003da2003c86c03be1a03b40003b0ae03a6da0396ee038da20384840381860378a6036ff4036a4003676c0356da0349840346e60341b6033a0c03328803300e032180031cc40315c4030ca003017c02f8ce02ee3802e5f802dfe402d9ec02d5fe02ce4202c89002c4d202bd7202b9d002ad6602a4cc029ac202991e029104028f6c028c40028aac0282ec02785e02756a0273f402710a0267100264440262e20260200252b802501c024af40244a2023fae023d3a02399a023602022dd2022b8402281c0224bc02204e021d0802169802147c02115a021050020b30020a2e02072a02023602013c01fc6601fb7001f89801f03c01ee6a01ed8401ebb601e90a01e66401e2e801e05401ddc601d4a401d3d401cfce01cca401c8be01c66e01c42401c122
def trace31_239 : List (ℤ × ℤ) := [(25538, 1572992), (51785, 106579)]
def qs31_233 : List (ℕ × ℤ) := unpack 162 0x90b1208f7dc089c640868ee0837d00808e207f9b407cd7c07b10c07a322076068070a4a06f31c06e7bc06d16e06879c0669d8063a88063164061f6e06053c05e3a205cb6205b3e605a4a6058e5e0571b40563ce0548d00528880522420503c404fdd604ec5e04e0fc04d04c04baba04b03804ab0a04a0cc04831e0470240466e20454d2044c00043f0a0426000421f003febc03f38403e15c03d6c603cc6803c90003beee03ae9803a50e039bb60398a2038f8803869c0380c2037ddc036cde035f30035c8003572e034f5203479c034510033624033148032a1a0320ba03154e030c6603018a02f91202f2d802ecb802e8b002e0c002daea02d71202cf8202cbc802bf0c02b63a02abee02aa3e02a1f002a04c029d0c029b6e02937a0288a60285a002841e0281220276e602740a02729e026fca026208025f5a025a12025396024e80024bfe024844024496023c2e0239d40236540232de022e54022af602245e022232021efc021dec0218aa0217a0021488020f74020e7402097c02088202059601fd0401fb2601fa3801f86001f5a201f2ea01ef5801ecb201ea1401e0b601dfe001dbc001d88001d48001d22201cfca01ccb201c82401c6a401c46a01c23401c17801bf4a01bafe01b77a01b14801b09a01af4001ad3e01ac9401aa9a01a94a01a8a2
def trace31_233 : List (ℤ × ℤ) := [(25677, 1683793), (52070, 164850)]
def qs31_229 : List (ℕ × ℤ) := unpack 170 0x9702a093382091ff608c2e6088e88085c8e082cd0081d5e07f06007d37007c5480781640729c407122e07069e06efec06a4ce068686065662064d16063ace06202605fdf805e54c05cd6605bde205a736058a0e057be8056072053f98053936051a3005142805026204f6ce04e5d204cfe004c53004bfe804b57e04974c0483fc047a92046830045f3804520604388c04346a04109a04053003f2b603e7f003dd6603d9ee03cfae03bf0e03b55a03abd803a8b6039f7403966003906c038d7a037c2e036e42036b8803661e035e200356460353b0034480033f90033840032eb6032316031a06030efc03065e03000802f9ca02f5b202ed9e02e7ae02e3c602dc1202d84a02cb5402c25a02b7e002b62a02adb402ac0a02a8bc02a716029efe0293fc0290e6028f60028c560281ec027f02027d90027ab0026cb00269f6026496025dfe0258d0025642025278024eba02462e0243c8024038023cb40238140234a8022df2022bbe02287802276202220a0220fa021dd60218aa0217a602129802119a020ea00205e802040202031002013001fe6401fba201f7fe01f54e01f2a401e91c01e84201e41001e0c201dcae01da4601d7e401d4be01d01c01ce9601cc5001ca1001c95201c71a01c2bc01bf2601b8da01b82801b6ca01b4be01b41201b20c01b0b801b00e01aeba01aad001aa2a01a83c019da4019bd2019a06
def trace31_229 : List (ℤ × ℤ) := [(25818, 1731348), (52362, 225464)]
def qs31_227 : List (ℕ × ℤ) := unpack 174 0x9b00809857409484409348c08d6a808a1d6086f6a083f40082fac08024807e51807d6d00792520739ec07222207167606ff9206b3ca06953e0664ae065b4c0648dc062df8060b7c05f29805da7c05cad605b3f805968c058846056c92054b6e0544fe0525b2051f9c050dae05020004f0de04daba04cff204caa004c01e04a1a6048e2c0484ac047220046914045bc4044212043de60419c6040e4203fb9e03f0c003e61c03e29e03d84603c78203bdb803b42003b0f803a7a0039e7803987603957e03840a03760003733e036dc80365b8035dcc035b30034be00346e2033f840335e4032a2a0321060315e2030d300306cc03008202fc5e02f43a02ee3c02ea4a02e28602deb402d1a202c89402be0202bc4602b3c002b21202aeba02ad1202a4e80299cc0296b00295260292140287940284a202832e028046027228026f680269fc026354025e1c025b880257b60253ee024b4e0248e202454c0241be023d140239a20232dc0230a2022d56022c3e0226d80225c802229c021d66021c5e021746021644021344020a7802088e02079a0205b40202e402001a01fc7001f9b801f70801ed6a01ec9001e85401e4fe01e0e201de7401dc0c01d8e001d43201d2a801d05e01ce1a01cd5a01cb1c01c6b401c31801bcbc01bc0a01baa601b89801b7e801b5e001b48801b3dc01b28601ae9201adec01abfa01a148019f74019da2019b3e0195f2019312
def trace31_227 : List (ℤ × ℤ) := [(25962, 1743159), (52658, 286314)]
def qs31_223 : List (ℕ × ℤ) := unpack 188 0x9f2c209dc8409b12e0972e4095ed008ff3e08c97808962608652008554408270e08095807face07b516075b1c0742e4073702071fb406d29206b37806820806787c0665b8064a5806273e060de605f55e05e57005ce2805b03405a1ae05857a0563be055d30053d540537220524e405190005078e04f10404e60a04e0a004d5ee04b6ea04a31804996c04868c047d54046fc80455a0045160042c9a0420e2040de80402d803f80403f47403e9ee03d8dc03cee603c52203c1ea03b86803af1603a8fa03a5f20394300385e4038316037d88037552036d42036a9a035b020355ee034e6e0344a20338b2032f6403240c031b340314b2030e4a030a140301ca02fbb002f7ac02efc602ebe202de9402d55c02ca9a02c8d602c02802be7202bb0c02b95c02b10c02a5be02a29402a102029de2029332029034028eb6028bc2027d64027a98027510026e4c0268fc02665c026278025ea00255d8025360024fb8024c1c02475c0243da023cf4023ab20237540236380230ba022fa4022c6a02271c02260e0220e0021fda021ccc0213d80211e40210ec020efe020c2002094a02058e0202ca02000e01f64401f56601f11601edb001e98201e70801e49601e15c01dc9801db0801d8b201d66401d5a001d35a01cedc01cb2e01c4b601c40001c29801c07e01bfcc01bdba01bc5c01bbae01ba5201b64c01b5a201b3a601a8c401a6e801a50e01a29e019d3c019a4c01964201952001948e01936e0191be018f86018e6c018de0018c3c01890201865a0185d20184c6
def trace31_223 : List (ℤ × ℤ) := [(26109, 1822584), (52961, 352067)]
def qs31_211 : List (ℕ × ℤ) := unpack 226 0xab3e00a839a0a6c180a3e4a09fc7409e73e09823c09496809132a08df5a08ce96089dc0087e5a086efc08254c07c63407ac9c07a00e07876c0735e607150806e0c806d6b206c2dc06a5ee0680d406660c064c1e063b480622ac06030605f3ac05d5de05b23605ab4a05899e058312056fc80563360550c80538f6052d5c0527a2051c5604fb8e04e69a04dc6204c86e04beb204b0600494ba04903e046960045cfc0448ee043d3e0431cc042e0a0422ea0410de04065603fc0403f8a003ee9403e4ba03de4203db1003c84a03b93003b63803b05803a7aa039f26039c58038bdc038680037e9203743603679a035dc40351c803486e03418c033ac8033654032d9203271e0322e0031a8603166a03085a02fe9c02f33e02f16202e83402e66402e2ce02e10602d83c02cc4802c8f002c74802c3fc02b8ae02b58402b3f202b0d402a1a4029eae0298d80291b0028c1202894c0285300281200277d802753c027160026d8e02688a0264d4025d8a025b2602579802566c02509e024f78024c0e024674024558023fdc023ec8023b8e023216023006022f00022cf60229f00226f00222fe022012021d2e0212d60211ea020d5c0209c402055a0202bc02002601fcbc01f7b401f60c01f39401f12401f05601edee01e92e01e54c01de7401ddb601dc3801da0001d94401d71401d5a201d4e801d37a01cf3801ce8601cc6e01c0ee01bef401bd0001ba6c01b4bc01b1a201ad5e01ac2a01ab9001aa5e01a89801a63e01a51401a48001a2c6019f5a019c8e019bfe019ae2019a5601993c01979801945c01912c018f14018bfa018a7001896c0187e80185e80184ea0182f20181f8017e96017da0017c34017bbc017aca0179620178ec01778801753c0170bc016f66016e84016e140168e401680a01679e01658201630401629c016090015ef0015dbc015c8a
def trace31_211 : List (ℤ × ℤ) := [(26267, 2062464), (53283, 464614)]
def qs31_199 : List (ℕ × ℤ) := unpack 270 0xbfe500b59180b25e80b0cfa0adc6a0a969c0a801e0a150609d8c4099f4209685009568a0922c209017808f12c08a30c083e380823140815c407fba607a53607825c074af6074044072b3a070c8e06e53806c8d406ad54069b7a068164065fd4064f8c062ff4060a260602ce05df1a05d82805c3b605b66205a2d8058996057d48057736056b3a05487a05324205276c0512440507f204f8c204db7204d6b004ad7a04a058048b14047eb004728c046e900462c4044fa40444780439880435ee042b460420d40419fa0416960402ae03f2aa03ef8403e94a03e01803d70e03d41603c29c03bcec03b48403a988039c280391ba038506037b1c0373d0036ca20367ea035ea20357ca03534c034a7003461403372c032cd80320c8031ed003151403132a030f5a030d7603042602f77a02f3ee02f22c02eeae02e2b202df5602ddac02da5e02ca4202c72002c0ee02b95802b36402b07402ac1802a7c8029df2029b2e02971602930a028db80289c802820e027f86027bc2027a8202745a027324026f84026992026866026296026170025e040253fc0251cc0250b6024e8c024b560248280243fa0240e0023dd00232d80231de022d0a02293a02248c0221c6021f08021b6a0216140214520211b6020f20020e44020bb60206ae02029001fb4e01fa8401f8f001f69601f5ce01f37c01f1f401f13001efaa01eb2801ea6a01e83201dc0001d9e801d7d601d51a01cf1201cbc801c74201c5fc01c55801c41401c23201bfb401be7801bddc01bc0601b86601b56e01b4d601b3aa01b31401b1ea01b02e01acbe01a95e01a72401a3da01a23a01a126019f8a019d6c019c5e019a4801993e0195a80194a40193220192a20191a2019024018fa6018e2c018bbe0186f801858e01849e018428017ea8017dc0017d4e017b1201786e0177fe0175d201741a0172d401718e01704c016c90016b56016a86016a1e0167b40165b801635e0161d0015ec0015c1c015afe015a400159e00159240158c60156f20154c80153b60152a6014f7e014f24014c64014c0c01485801475a01460801450e01446601441401436e014224014130013f9a013f48013db8013b8e013a0601391c01374e01370201366a01361e
def trace31_199 : List (ℤ × ℤ) := [(26437, 2306365), (53621, 617247)]
def qs31_197 : List (ℕ × ℤ) := unpack 280 0xcd8820c1d7c0b76980b42e20b29b40af8a40ab2220a9b680a2f3a09f25c09b8440980c4096ed0093a800918e009086a08b97e0853a4083838082ac608106607b9140795e0075dea07531c073ddc071ee006f72406da7606beae06aca606924c067066065ff40640080619d806126c05ee5c05e75805d2b005c53a05b17e0597fa058b8c05856c057950055634053fc40534d0051f720515040505ae04e81204e34404b9a204ac5e0496e4048a5e047e1c047a14046e2a045ad8044f900444820440e004361c042b8e0424a2042136040d1a03fcec03f9c003f37403ea2a03e10a03de0803cc6203c6a203be2403b30c03a58a039b02038e2c038428037cca03758a0370c403676403607a035bf00352fe034e96033f860335180328ea0326ec031d18031b2803174e031566030bfe02ff3002fb9c02f9d402f64c02ea3202e6ce02e52002e1c802d18202ce5802c81802c06c02ba6a02b77202b30a02aeb002a4be02a1f4029dd00299ba02945a0290620288920286040282360280f4027abc0279820275d8026fd8026ea80268ca0267a002642c025a080257d40256ba02548c02514c024e180249de0246bc0243a402388e0237920232b0022ed8022a1e02275002248a0220e4021b800219ba02171602147a02139c021108020bf20207ca02007601ffa801fe1001fbb001fae601f88e01f70201f63c01f4b201f02401ef6401ed2601e0d401deb801dca001d9de01d3c401d07201cbe201ca9801c9f201c8ac01c6c401c44001c30201c26201c08801bce001b9de01b94601b81601b77e01b65201b49001b11801adb001ab7001a81e01a67801a56201a3c201a19e01a08e019e72019d660199c60198c001973a0196b80195b60194340193b4019238018fc2018af001898201889001881801828a0181a001812c017eec017c40017bce01799e0177e201769601754e017408017044016f06016e34016dcc016b5c01695a0166fa01656801624e015fa4015e84015dc4015d64015ca6015c46015a6e01583e01572a0156160152e601528c014fc4014f6c014bae014aac01495801485a0147b201475e0146b601456a0144720142d80142860140f2013ec2013d36013c4a013a78013a2a0139900139440137c60136000135b401336001331601323a0131a801315e012ff4
def trace31_197 : List (ℤ × ℤ) := [(26611, 2350756), (53963, 697697)]
def qs31_193 : List (ℕ × ℤ) := unpack 297 0xd3ebe0d1caa0c5dc40bb36a0b7ea00b64ee0b32da0aeae20ad3b00a65420a272209ebd609b32e09a0dc096b7809492409385808e7c8087fd20863d608561c083b2e07e20e07be200785000779f80764480744a8071c1a06fed206e27806d01006b52a0692900681c6066132063a360632a4060dd40606ac05f19605e3d805cfb205b5a805a8f805a2b605965a057286055b9c055070053aa0052ffc05205405021a04fd3404d2b404c52a04af3c04a2740495f20491d60485ac0471f204666e045b26045770044c740441ae043a9e04371e042298041216040ed804086c03feee03f59e03f28e03e08803daac03d20003c6ae03b8e403ae2203a1080396d0038f4a0387e4038306037972037266036dc20364a00360220350c203461c0339ae0337a4032d9c032ba20327b60325c2031c28030f16030b6e03099e03060402f9a802f63402f47c02f11202e07802dd3c02d6da02cf0602c8e202c5da02c15c02bcea02b2c402afec02abb202a78602a20a029dfc029604029366028f84028e3c0287e40286a20282e6027cc6027b900275920274620270dc0266820264420263240260e8025d98025a520256020252d0024fa6024458024356023e5a023a6e02359a0232be022fe8022c2e0226ae0224de02222c021f82021ea0021bfe0216ce02128e020b14020a420208a202063602056802030402016e0200a401ff1201fa6c01f9a801f75e01eacc01e8a401e68201e3b001dd7601da1401d56a01d41801d37001d22201d03201cda001cc5a01cbb801c9d401c61801c30801c26c01c13601c09a01bf6601bd9c01ba1201b69601b44c01b0e801af3a01ae1e01ac7601aa4601a93001a70801a5f801a24401a138019faa019f26019e1e019c96019c12019a8e01980c01931e0191aa0190b4019038018a8c01899e0189280186da0184220183ae018172017fac017e5a017d0c017bbe0177e60176a20175cc0175600172e40170d8016e6a016cd00169a60166ee0165c60165040164a20163e001637e01619c015f60015e46015d2c0159ec0159900156ba01566001528e01518801502c014f28014e7c014e26014d7c014c28014b2c01498a01493601479801455c0143ca0142d80140fc0140ae014010013fc2013e3c013c6c013c200139c00139740138920137fe0137b201364001351a01328c012f36012ea8012dd6012cc0012a9a012a560129ce0128be0126a60126640125de0124d801241201234e
def trace31_193 : List (ℤ × ℤ) := [(26786, 2474947), (54317, 761912)]
def qs31_191 : List (ℕ × ℤ) := unpack 307 0xda9420d62400d3fd00c7eea0bd2c60b9d700b83780b50e00b08260af0b60a81200a42580a066e09cd3009baaa0984b809620809510e08ffa808969a087a52086c7408513e07f73007d2e207992a078e0407781a075824072f2807119206f4ec06e25406c72406a42e06933806724c064ae8064342061e0e0616d206018405f3a205df4605c4f605b82405b1d205a5560581200569fa055eb00548a6053de4052e12050f88050a9204dfa204d1f204bbcc04aee204a23e049e160491ca047ddc04723a0466d40463140457fa044d180445f404426c042dae041cfe0419b804133a0409a404003c03fd2203eaee03e50003dc3e03d0cc03c2de03b80003aac203a06e0398d403915a038c700382c2037ba40376f4036dba03692e0359a6034ee403425403404403362203342203302a032e3203247e03174a0313980311c2030e1e0301a202fe2402fc6802f8f402e82e02e4e802de7602d68e02d05a02cd4a02c8be02c44202ba0002b72002b2dc02aea402a91a02a500029cf2029a4e029662029516028eac028d680289a2028370028238027c2a027af8027766026cf2026aac02698a0267480263f00260a0025c4402590a0255d8024a6c02496602445e024068023b860238a20235c6023202022c72022a9e0227e602253402244e0221a6021c6802181e02108e020fba020e16020ba2020ad40208680206ce02060202046c01ffba01fef401fca401eff001edc201eb9a01e8c001e27601df0a01da5401d90001d85601d70401d50e01d27601d12c01d08801cea001cada01c7c001c72201c5ea01c54e01c41601c24801beb401bb2e01b8de01b57001b3be01b29e01b0f201aebc01ada401ab7601aa6201a6a601a59801a40401a37e01a27401a0e801a064019eda019c520197580195e00194e601946a018eae018dbe018d46018af20188320187be01857a0183b001825c018108017fb8017bd6017a8e0179b601794a0176c60174b40172400170a2016d70016ab00169860168c001685e01679801673601655001630e0161f00160d4015d8a015d2e015a500159f601561a0155100153b00152aa0151fe0151a60150fa014fa2014ea4014cfc014ca8014b060148c601472e01463a01445801440801436a01431a014190013fbc013f70013d08013cbc013bd8013b42013af60139800138560135c20132620131d4013100012fe6012dba012d76012cec012bda0129bc0129780128f20127e801272201265c0125d8012452012410012150012092012052011f96011f18011e5e
def trace31_191 : List (ℤ × ℤ) := [(26964, 2548378), (54676, 821736)]
def qs31_181 : List (ℕ × ℤ) := unpack 330 0xe91200e6a7a0e1f8c0dfb360d2fa60c7a000c41b80c26500bf0ec0ba42e0b8b720b15b20ad3720a94380a57d00a44460a0b5809e6be09d4d4097eee09101208f23c08e39808c6e20867da08418a0804a007f8de07e1be07c0040794c407758c0757520743b007270207021c06f03606cd7806a3e8069bd6067494066cf20656760647d006325406169006090a06025c05f53005cefa05b68c05aaa205936005880605775605571a0551e005249005162004febe04f11e04e3c604df6404d26c04bd6404b11e04a51604a12004956a0489ee048264047eaa0468c804572c0453b8044cde0442c00438d204358c042256041c160412d80406c403f81003ec9a03dea003d3ba03cbb403c3d203bea003b46a03ace603a7f4039e3803996c038908037dae03706c036e4003638e036172035d42035b2e0350f0034302033f1c033d2c033954032c280328780326a203230003114a030dd803070a02feb202f82602f4ea02f02002eb6202e09002dd8802d90602d49402ceba02ca6802c1e802bf1e02bafa02b99c02b2d802b18202ad8602a6fe02a5b2029f50029e0c029a4a028f40028cda028ba80289480285c0028240027da8027a400276e0026ad20269be02646e026040025b1a02580c02550802510e024b3002494202466202438c02429a023fcc023a440235bc022dc2022ce4022b260228920227b60225280223780222a20220f4021c00021b2e0218be020b5602090a0206c20203c201fd1e01f98201f48801f32201f26e01f10a01eef801ec3c01eae001ea3201e82e01e43401e0ee01e04801defe01de5801dd1001db2801d76201d3aa01d13a01cd9a01cbd201caa201c8de01c68a01c56001c31401c1f001be0001bce201bb3801baac01b99201b7f001b76401b5c601b31a01add801ac4c01ab4401aac201a4b401a3b801a33801a0c4019ddc019d62019b0001991c0197b401964e0194ec0190d2018f78018e94018e22018b7a01894c0186b40185000181a0017eba017d80017cae017c46017b78017b1001790e0176ac01757e0174520170da017078016d72016d120169000167e80166760165600164aa01644e01639801622e016120015f62015f0a015d50015af00159400158400156440155f00155480154f4015354015166015116014e8c014e3c014d4c014cac014c5e014ad20149980146e00143500142ba0141da0140b0013e66013e1c013d8c013c6a013a300139e801395a0138420137700136a001361401347801343401314c013084013040012f7a012ef6012e30012c68012ba4012b24012ae4012a240129a40128e601276c0126b00125f40124440123ca0123120121a60120b6012004011f8c011c90011a8801196a011886011816
def trace31_181 : List (ℤ × ℤ) := [(27153, 2705983), (55054, 1008026)]
def qs31_179 : List (ℕ × ℤ) := unpack 331 0xf8b1e0ebaca0e93b60e47f20e23340d555e0c9db00c64c80c49120c13140bc57a0bac780b35680af26a0ab27c0a75660a61a40a28120a031009f0f2099a180929fe090bd208fd0608dffc087fe4085926081b90080faa07f84807d63007aa74078ae2076c52075878073b7807162807041006e0ee06b6e606aebc06870c067f540668980659c806440e0627fa061a4c06138c06063a05df9805c6e405bad805a3540597da0586f80566620561180533460524ac050d0804ff4004f1c404ed5404e03604caf204be8804b25e04ae5e04a2860496e8048f4a048b8604756404639604601804592a044ef00444e6044198042e2a0427d6041e7e04124804036a03f7d203e9b203deac03d69003ce9603c95603bf0403b76a03b26a03a89003a3b80393240387aa037a42037810036d3e036b1e0366e20364c8035a6c034c5603486603467003428e03353a033180032fa6032bf8031a10031694030fb20307420300a402fd6002f88602f3bc02e8cc02e5ba02e12c02dcac02d6c202d26202c9cc02c6fa02c2ca02c16802ba9002b93602b52e02ae9402ad4402a6d002a58802a1ba0296920294240292f0029088028cf602896e0284c8028156027dec0271bc0270a6026b4602670c0261d6025ec0025bb40257ae0251c0024fcc024ce4024a0402491002463a0240a2023c0e0233fe02331c02315a022ebe022de0022b4c0229960228bc02270c022208022134021ebe02112e020edc020c8e0209840202ce01ff2801fa2001f8b401f80001f69801f48001f1ba01f05c01efac01eda201e99c01e64e01e5a601e45801e3b001e26601e07601dca601d8e401d66c01d2c401d0f401cfc201cdfa01cb9e01ca7201c82001c6f801c2fa01c1da01c02c01bf9e01be8201bcda01bc4e01baaa01b7f601b2a601b11401b00a01af8601a96801a86801a7e801a56c01a27c01a200019f96019dae019c42019ad801997201954c0193f0019308019294018fe6018db0018b120189580185f00183000181c20180f0018086017fb4017f4c017d44017adc0179ac01787c0174fa017496017188017126016d08016bee016a760169600168a601684a0167920166240165120163500162f6016138015ed0015d1c015c18015a180159c20159180158c401572001552c0154da01524a0151f8015106015064015014014e84014d48014a860146ec0146540145720144460141f40141aa014118013ff4013db2013d6a013cdc013bbe013aea013a1801398c0137ea0137a60134b40133ea0133a60132de013258013190012fc2012efe012e7c012e3a012d78012cf8012c36012ab80129fa01293e01278801270c0126540124e40123f001233a0122c2011fbe011db0011c8e011ba8011b36
def trace31_179 : List (ℤ × ℤ) := [(27346, 2724199), (55438, 1108073)]
def qs31_173 : List (ℕ × ℤ) := unpack 332 0x1043201015200f3d920f15240ec6be0ea0b80dcbc00d0db40cd2d20cb6260c7e480c2dfe0c141e0b98ec0b539c0b11760ad2420abdd00a82400a5bf40a493609ef58097b5c095c24094cd4092eca08cb5c08a34608638c08573e083f0c081bc407ee8407cdda07ae3a0799b0077bae07551407425a071e0006f28406ea1206c10006b90406a17e06922a067bb0065ea206507c064980063bb60613bc05fa2e05edb805d56205c98205b80c0596520590da0561720552560539e0052b9e051daa051914050b8204f58004e8a804dc1204d7ee04cbac04bfa804b7c604b3e0049cfa048a8e0486f0047fc6047530046acc046762045346044cbc04431004366e04270c041b0e040c7004010803f8a403f06203eaf603e04603d86803d33c03c90c03c40803b2e203a7000399220396dc038bac0389760385160382ea03783203699e03658a036384035f7e0351b6034dda034bf003482203359c033200032ae0032226031b4c0317ec0312e8030df20302a002ff7402fabe02f61602eff602eb7002e28c02dfa202db4e02d9de02d2ca02d16402cd3a02c66402c50a02be5a02bd0802b91802ad8e02ab0a02a9ca02a74e02a39c029ff4029b2402979402940c02876e0286500280c0027c600276fc0273cc0270a4026c7a026658026452026152025e58025d5c025a6c0254a2024fe602478e0246a40244d202421e02413a023e8e023cca023be8023a280234f802341e023190022388022122021ec0021b9a0214aa0210e2020bae020a3602097a0208060205dc0202fe0201920200de01fec201fa9801f72c01f67e01f52401f47801f32001f12001ed2e01e94c01e6bc01e2f401e11401dfd801ddfe01db8e01da5801d7f001d6c001d2a001d17401cfb801cf2401cdfe01cc4801cbb601ca0401c73801c1ba01c01a01bf0601be7e01b82a01b72001b69c01b40a01b10001b08001ae0001ac0601aa8e01a91801a7a601a35a01a1f201a10201a08a019dc4019b7c0198c60196fc01937601906e018f24018e4a018ddc018d04018c98018a7e0188000186c401858a0181ea018182017e58017df40179b201788c0177080175e80175280174c801740a01728e017174016fa2016f46016d78016afa01693801682c0166180165c00165100164b80163060161020160ac015e06015db0015cb6015c0e015bbc015a1e0158d60155fc0152440151a60150bc014f86014d1e014cd2014c3a014b0c0148b601486c0147d80146b20145d60144fc01446c0142bc014274013f6a013e98013e52013d82013cf8013c2a013a4c0139800138fa0138b60137ee0137680136a001351401345001338c0131c8013148013088012f0c012e10012d54012cd80129b801279801266c01258001250a
def trace31_173 : List (ℤ × ℤ) := [(27548, 2779409), (55834, 1155828), (84241, 112885)]
def qs31_167 : List (ℕ × ℤ) := unpack 333 0x116e4610d8b410a90c0fc9be0f9fdc0f4ea60f27440e4aa40d85c40d48c40d2b100cf1300c9e040c83360c03960bbbca0b77420b35ca0b209c0ae2e80abb3c0aa7d20a4ab809d29209b23a09a25e09833e091c3e08f2b808b0b408a3f4088ae40866580837780815a207f4de07df9807c08207988407851e075f7607326a0729aa06ff1e06f6d806de7a06ce9a06b750069938068a9006835406750c064ba206312806243e060b0a05febc05eca405c9b605c40c0592f00583480569f2055b2c054cb80547f60539e805231e0515ce0508c405047a04f7c804eb5604e32c04df2004c76804b45204b09404a928049e3204936e048fe2047b10047448046a44045d2e044d3e0440d20431ac0425dc041d2a04149e040efe0403ec03fbc603f66a03ebde03e6ac03d4e803c89803ba3a03b7e003ac4803a9fe03a57603a33603981c0389020384c80382b0037e8603703e036c3e036a42036650035320034f64034802033ef80337e0033460032f2c032a0a031e50031b06031624031152030afc03064a02fd1602fa1002f59402f41802ecc202eb5002e6fe02dfea02de8202d79602d63802d22402c63002c39402c24802bfb602bbe202b81802b31c02af6a02abc4029eb2029d880297c602933e028da8028a5a0287160282c6027c6a027a5202773602742002731c027010026a1202652a025c84025b920259b00256e40255f602533202515e025074024ea40249440248620245be0237340234b8023240022efe0227cc0223e2021e7e021cfa021c38021ab602187602157e02140602134a02111c020cca02094002088c02072602067202050e0202fe01fee601fae001f83a01f44e01f25e01f11401ef2c01eca401eb6201e8e601e7aa01e36201e22e01e06001dfc801de9801dcd201dc3a01da7a01d79401d1e201d03401cf1601ce8801c7fa01c6e601c65e01c3b401c08e01c00a01bd7401bb6801b9e201b85e01b6de01b26c01b0f601affe01af8201aca201aa4401a77601a59c01a1f6019ed0019d7a019c98019c28019b46019ad60198aa0196160194ce01938a018fc6018f5c018c16018bae01874401861401848201835601829001822e018168017fe0017eba017cd8017c78017a9a01780401763201751c0172f601729a0171e401718a016fc8016db0016d58016a98016a4201693c01689001683a01668e01653a016246015e6a015dc8015cd4015b940159160158c801582a0156f20154860154380153a001526e01518c0150aa015014014e54014e0a014ae4014a0a0149c20148ea01485c0147860145960144c40144380143f20143220142980141ca014030013f64013e9a013cc4013c40013b7a0139f00138ea0138280137a801346a01323601310001300a012f90
def trace31_167 : List (ℤ × ℤ) := [(27758, 2841913), (56243, 1263698), (84839, 179167)]
def qs31_163 : List (ℕ × ℤ) := unpack 334 0x12800811dbc61142881111b6102cee1002040faed00f86760ea46c0ddab60d9c380d7dca0d427e0ced460cd1d00c4f100c05800bbf4a0b7c360b66840b274c0afea60aeac20a8b600a104609ef2409dee409bf0209557a092af008e74c08da3c08c08e089b1c086b1608486c0826da08110e07f13407c83c07b45c078dc8075fa00756aa072b120722980709a206f95e06e18206c2ac06b3a806ac3e069d9c06732e06580e064ad40631000624660611dc05ee1205e84405b5f405a5ea058bf4057cd2056e02056924055abc0543620535c00528640524000516fe050a3c0501e004fdbc04e56e04d1e004ce0a04c67004bb3404b02c04ac8c049736049044048600047898046844045b8a044c06043fea043702042e4004287e041d260414ce040f5004048003ff2e03ecfa03e05e03d1a603cf3c03c35c03c10403bc5e03ba1003aeb0039f38039ae40398be0394780385d80381c0037fb6037bac03680203642e035ca003535c034c1803488203432e033dec0331e8032e8a032988032498031e1803194c030fdc030cc403082a0306a602ff2202fda602f93a02f1f802f08802e97202e80a02e3de02d79c02d4f202d39e02d0fa02cd0e02c92e02c41202c04a02bc8c02af2802adf602a81002a36a029db2029a500296f602928c028c080289e40286b402838a028280027f6202793c027436026b5a026a620268740265960264a20261ce025fee025efe025d220257a20256ba02540402452002429402400c023cb6023558023154022bce022a4002297a0227ee0225a0022296022114022054021e180219ac02160a0215520213e202132c0211c0020fa0020b7002075002049a02009401fe9801fd4801fb5201f8ba01f77201f4e401f3a001ef4001ee0201ec2a01eb8e01ea5601e88401e7ea01e61e01e32601dd5001db9801da7401d9e201d32a01d21001d18401ceca01cb9001cb0801c86201c64a01c4ba01c32e01c1a401bd1601bb9601ba9801ba1801b72601b4ba01b1da01aff401ac3601a8fe01a7a001a6b801a64401a55e01a4ec01a2b201a00c019ebe019d7001999601992a0195ce0195640190de018fa6018e0a018cd8018c0c018ba8018adc01894a0188200186300185ce0183e401813e017f60017e44017c10017bb2017af8017a9c0178ce0176aa01764e01737e01732601721a01716a017112016f5a016dfe016af801670401665e01656401641a01618e01613e01609c015f5c015ce2015c92015bf6015abc0159d40158ec01585201568801563c0153020152240151da0150fc01506a014f8e014d94014cbc014c2c014be6014b10014a820149ae01480a01473a01466a01448a0144020143380141a4014098013fd2013f4e013bfc0139ba01387e013780013704
def trace31_163 : List (ℤ × ℤ) := [(27975, 2875322), (56661, 1247931), (85452, 364605)]
def qs31_157 : List (ℕ × ℤ) := unpack 335 0x13adb0133508128a7e11eb6411b8b410cb2e109ea210483e101e5a0f33ac0e62420e21600e01c80dc4380d6bbe0d4f3c0cc77c0c7b1c0c32380bec940bd60c0b946a0b6a380b55900af28a0a72bc0a50540a3f760a1e5c09b0cc0984a0093e680930d809163008ef4e08bd7208997408769a085ffa083ee808145e07ffbc07d7b007a7c4079e76077134076868074e7c073d980724d40704d006f53806ed8606de5606b248069620068864066d9406607e064d3e06281606221005edd205dd2c05c23a05b28205a322059e14058f200576e20568ba055ada05564a0548ca053b8c0532dc052e9005155605010804fd0c04f52804e97e04de0a04da4604c42004bcea04b24204a45604936204862c04761004697e04604004572604512c044566043cbc043708042bce04264804136204064a03f70203f48203e82c03e5be03e0ea03de8603d2b603c2a603be2803bbee03b77e03a84e03a40e03a1f2039dc003895603855c037d840373e6036c5a0368a0036318035da403512a034daa034878034358033c9a03379c032dd0032a9a0325d4032440031c74031ae8031652030ec8030d4c0305ee03047a03002402f36c02f0a602ef4602ec8802e87602e46e02df2202db3402d75002c96a02c82e02c20e02bd3a02b74a02b3c602b04c02abb602a4f402a2ba029f6a029c22029b0c0297d0029170028c38028306028204028004027d0a027c0c02791c027728027630027444026e8c026d9a026acc025b560258b0025610025298024af20246c802410c023f6e023ea0023d06023aa202377a0235ea0235220232d0022e38022a720229b40228360227780225fe0223ca021f70021b2802185802142c02121c0210be020eb6020c04020ab002080a0206ba02022c0200e401fefa01fe5801fd1401fb3001fa9001f8b201f59c01ef8e01edc401ec9601ebfe01e50401e3e001e34e01e07a01dd2001dc9401d9d401d7a601d60601d46c01d2d201ce1801cc8a01cb8201cafe01c7f001c56a01c26e01c07601bc9401b93c01b7d001b6e001b66801b57a01b50201b2b201aff401ae9801ad3e01a93e01a8cc01a55001a4e201a030019eec019d42019c02019b30019ac60199f401985201971c01951a0194b40192b8018ff8018e08018ce0018a96018a360189740189140187340184fa01849c0181b0018154018040017f88017f2c017d64017bfa0178d80174bc01741001730e0171b6016f12016ebe016e16016cca016a360169e40169420167fe01670c01661a01657c0163a0016350015ff8015f10015ec4015dde015d46015c62015a540159740158de0158940157b80157240156480154940153bc0152e40150f2015064014f92014dee014cd8014c0a014b800148100145b801446e0143680142e6
def trace31_157 : List (ℤ × ℤ) := [(28203, 2950378), (57096, 1248605), (86088, 567666)]
def qs31_151 : List (ℕ × ℤ) := unpack 336 0x153e0a1475de13f86813471812a1ac126cf81176021147b010edde10c2500fce500ef4920eb11c0e90420e50420df4440dd69e0d497a0cfa120cae480c65e00c4e720c0a360bde560bc8dc0b61e60add040ab93e0aa7b40a85480a135e09e572099c70098e5609729e094a3209165a08f0ee08ccb208b52a0892c808668e08511a08277607f5a407ebf607bce807b3c20798ce078740076d7e074c36073c0007340007243406f66606d92006cad806aef606a15c068d5a0666b8066072062a220618d205fcce05ec7805dc7a05d73805c7ac05ae76059fc0059154058c96057e8a0570c60567be05634605490a0533f0052fca052796051b76050f8e050ba204f49a04ed1c04e20804d38e04c1ee04b43004a370049660048cc204834e047d160470d80467d60461e804563c04507e043cd8042f3a041f56041cbc040fea040d6204085e0405e003f99a03e8e603e43a03e1ea03dd4e03cd8203c91803c6e603c28a03ad5003a92e03a104039704038f2c038b4c03858e037fe00372e8036f440369de036488035d86035856034e28034ad00345da034436033c18033a7e0335b8032de4032c560324ae03232c031eaa031170030e8e030d20030a4603060a0301da02fc5802f84202f43802e5c402e47a02de1c02d91802d2ec02cf4402cba602c6e202bfda02bd8802ba1802b6b002b58e02b23202ab9002a622029c92029b8802997202965a02955202924402903e028f3c028d3a02874802864e02836202735002708e026dd4026a3a026244025df00257fa02564c0255760253ca02514e024e06024c66024b9602492c02446602407a023fb4023e28023d62023bd802398e023508023096022da802295002272c0225c00223a40220d8021f74021cb4021b5602169c02154602134802129e02114e020f58020eb0020cc002098c02034002016402002801ff8c01f84a01f71a01f68201f39201f01601ef8201eca601ea6401e8b401e70801e55e01e07401ded601ddc401dd3c01da0c01d76e01d45401d24801ce3e01cac401c94a01c85001c7d401c6dc01c66001c3f801c11e01bfb401be4c01ba2201b9ae01b60e01b59a01b0ba01af6a01adac01ac6201ab8601ab1801aa3e01a88c01a74801a53201a4c801a2b8019fdc019dd8019ca6019a440199e00199160198b20196c001947001940e0191040190a4018f84018ec4018e66018c8c018b140187d001838c0182d80181cc018068017da8017d50017ca2017b4801789a01784601779c01764c0175500174560173b00171c2017170016df4016d04016cb4016bc4016b26016a3a01681601672e0166920166460165600164c60163e201621c01613c01605c015e56015dc2015ce6015b32015a1201593c0158ae0155180152aa015152015042014fba
def trace31_151 : List (ℤ × ℤ) := [(28439, 3033930), (57549, 1368268), (86746, 671807)]
def qs31_149 : List (ℕ × ℤ) := unpack 337 0x16620415870814bc2c143d0813895812e1b212ac4a11b20211831011280a10fbe61004a00f27f60ee3980ec24e0e81700e24380e062c0d77240d26a80cd9da0c907a0c78bc0c33940c071e0bf15a0b89020b02580ade180acc520aa9700a35fe0a077409bd7609af2c099314096a1e093594090fa808eaee08d31608b03e08836c086dae08437a0810fe08072e07d78007ce3a07b2ea07a11e0787040765480754dc074cc0073cbe070e5406f0a806e22e06c5ee06b82406a3de067cb606765c063f52062dc60611600600d205f09e05eb4a05db8805c1fc05b31205a476059fa605916c058378057a520575ca055b340545d005419e05394c052d020520f2051cf80505a204fe0a04f2ce04e42404d24804c45a04b36204a624049c660492d0048c8204801a0476f80470f6046522045f50044b66043d9c042d82042ade041de0041b5004163a0413b404074403f65603f19a03ef4003ea9603da9403d61a03d3e003cf7403b9f203b5c203ad7e03a35a039b6803977a0391a8038be6037ec2037b120375980370320369160363d6035982035620035118034f6e0347360345960340c00338d003373e032f7c032df4032962031bfa03191003179c0314b803106e030c3003069a03027602fe5e02efb802ee6a02e7f602e2e202dca002d8ec02d54002d06c02c94c02c6f402c37602c00202bede02bb7402b4bc02af3c02a58c02a47c02a260029f3e029e34029b1a02990c0298060295fe028ff8028efa028c04027bba0278f002762c027286026a76026612026008025e54025d7a025bca0259460255f202544c02537a025106024c3002483802476e0245dc024514024386024134023c9e02381c0235240230be022e92022d22022afc0228280226c00223f6022292021dc8021c6e021a6a0219be02186802166c0215c20213ca02108c020a2a02084802070802066801ff1001fddc01fd4201fa4601f6be01f62a01f34401f0f801ef4401ed9201ebe201e6e801e54401e42e01e3a201e06a01ddc201da9e01d88a01d47201d0ec01cf6e01ce7001cdf201ccf601cc7801ca0801c72401c5b601c44a01c01201bf9c01bbee01bb7a01b68801b53401b37201b22201b14401b0d401aff601ae3e01acf801aada01aa6e01a85601a57201a36601a230019fc6019f60019e94019e2e019c360199de01997a0196660196040194e00194200193be0191de019062018d120188c001880a0186fa0185900182c801826e0181be018060017daa017d52017ca8017b52017a520179560178ac0176b80176640172dc0171ea0171980170a6017006016f16016cec016c00016b62016b14016a2c0169900168a80166de0165fa01651601630a016274016196015fdc015eb8015dde015d4e0159ac0157340155da0154c601543c
def trace31_149 : List (ℤ × ℤ) := [(28680, 3041871), (58007, 1397944), (87412, 825875)]
def qs31_139 : List (ℕ × ℤ) := unpack 338 0x1850b017fe3e171382163a0e15b1c414f126143d7214043212f7e812c5961264041234b2112ba2103f180ff5d00fd2200f8c980f28aa0f08760e6f220e18de0dc6880d77e00d5e6e0d144c0ce4a20ccd500c5d740bcd1a0ba63e0b93300b6dcc0af20c0ac02a0a70d80a61880a436a0a178209df3009b68a098f2c09759e0950440920380908ea08dbac08a58e089b0a0867ec085dfc0840b4082da20811a607ed7e07dbe207d33207c2080790480770780760f40742ac0733e4071e2806f43006ed6206b260069f92068122066f62065e0406584e06476a062c08061c0a060c6006073a05f7f805e90405df3405da5805bdda05a6ec05a26c059980058c56057f66057b240562200559fc054df2053e3a052b14051c260509f404fbc204f15004e70a04e04a04d2fe04c93404c2c204b61404afd8049a7e048bb6047a7204779e0469b00466f204617e045eca045174043f50043a3c0437b80432b604218e041cc0041a5e0415a203fe9403fa1603f13a03e65c03ddd603d9a003d36203cd3803bf2003bb2c03b55003af8403a7e603a244039734039392038e2e038c660383960381d8037caa037426037278036a2603688203639c03553e03521e035090034d780348de034452033e540339e40335800325cc032466031d7c03180a031154030d5c03096e03044002fc9c02fa1a02f65c02f2a802f16e02edc802e69202e0ac02d64a02d52802d2e602cf8802ce6a02cb1802c8e402c7cc02c59e02bf2a02be1a02baec02a97802a67a02a382029f980296f4029240028bc60289f202890a02873a0284860280f6027f32027e52027bb0027682027240027168026fb8026ee2026d36026aba0265d00260fa025dcc0259160256c20255360252ea024fe0024e60024b620249e60244c202435002412602406e023f00023cde023c2a023a0e023692022fba022db6022c60022bb40223d402228a0221e4021eb2021aea021a4a02172e0214ba0212e4021114020f460209ee02082c02070202066e0202fa02002201fcc201fa8a01f62601f26001f0c601efb601ef2e01ee2001ed9a01eafc01e7e201e65a01e4d401e04e01dfd001dbde01db6201d61401d4a801d2c601d15e01d06e01cff801cf0a01cd3201cbd401c99001c91c01c6de01c3c401c19201c04601bdb001bd4201bc6801bbfa01b9de01b75a01b6f001b3a401b33a01b20201b13201b0ca01aec801ad3001a9a401a50001a43e01a31a01a198019e9a019e3c019d7e019c0601991e0198c201980a01969c01958a01947a0193c60191ae019154018d8c018c86018c30018b2c018a8001897e01872c01863001858801853401843a01839401829c0180ae017fba017ec8017c94017bf4017b0601792c0177f401770a01766e01728c016fe6016e72016d4a016cb6
def trace31_139 : List (ℤ × ℤ) := [(28937, 3142582), (58500, 1603108), (88125, 952766), (117767, 89290)]
def qs31_137 : List (ℕ × ℤ) := unpack 339 0x1a71ec18ab901857ea1769c0168d1e1602d8153f6a148916144f00133ecc130bbe12a8be1278bc116bce107bd0103174100d400fc6b40f61500f40a40ea5140e4d8c0dfa040daa360d90640d452e0d14d20cfd280c8baa0bf9340bd1c80bbe720b98820b1af40ae8560a97de0a88540a69c60a3d380a041409dad609b2e60998f8097312094252092aae08fcc608c5de08bb32088756087d40085f8c084c32082fce080b1e07f94007f07007df0607ac8c078c46077c88075dce074ed00738c2070e2c07074406cb6806b85206997006876e0675ce067004065ee00643180632e00622fa061dc0060e4605ff1a05f52605f03805d35005bc0c05b77a05ae6e05a1120593f2058fa005763e056dfa0561c60551d2053e64052f3e051cc8050e620503ca04f95e04f28204e50404db1604d48e04c7b004c15c04abb4049cb2048b30048850047a2e0477660471de046f20046198044f30044a0804477a0442660430fe042c200429b40424e6040d800408f203fff403f4f003ec4a03e80403e1ae03db6c03cd2003c91e03c32c03bd4a03b59003afd803a4a003a0f0039b780399aa0390b8038ef40389b2038110037f5a0376ea03753e0370460361b4035e86035cf20359ce035524035086034a720345f203417e03319003302603292003239a031ccc0318c40314c8030f860307c603053a03016e02fdac02fc6e02f8ba02f16a02eb6e02e0e602dfbe02dd7202da0802d8e802d58802d34c02d23002cffa02c96e02c85a02c52202b36a02b06202ad5e02a96602a0a2029bdc02954a0293700292840290ac028df0028a520288880287a20284f8027fb6027b64027a880278d40277fa0276480273c2026ec60269de0266a40261dc025f80025dee025b9a0258840256fe0253f4025274024d3c024bc40249920248d802476402453c024484024260023ed80237e60235da02347e0233d2022bd4022a840229dc0226a00222c8022226021f00021c80021aa60218ce0216f802118e020fc4020e96020e00020a7e02079c0204300201ee01fd7c01f9a601f80601f6f201f66801f55601f4ce01f22801ef0201ed7401ebe801e75201e6d001e2d201e25201dcf201db8001d99601d82801d73601d6be01d5ce01d3ee01d28a01d03e01cfc801cd8201ca5c01c82401c6d001c43201c3c201c2e401c27601c05001bdc401bd5801ba0001b99401b85801b78401b71c01b51201b37401afda01ab2601aa6001a93801a7b001a4a801a44801a38801a20a019f18019eba019dfe019c8a019b76019a620199ac01978a01973001935a0192500191f80190f2019042018f3e018ce2018be2018b38018ae20189e401893c01884001864c01855401845e01822201818001808e017eae017d70017c84017be60177f40175440173cc0172a001720a
def trace31_137 : List (ℤ × ℤ) := [(29199, 3188088), (59000, 1551587), (88848, 1003659), (118707, 279468)]
def qs31_131 : List (ℕ × ℤ) := unpack 340 0x1c0f5a1ba7fe19ccd4197558187c4617958a1704ee16388c1579de153d1e14207413eb10138386135152123812113d1610ef5210c976107fb01015a60ff37a0f50ca0ef5420e9de60e4a6e0e2f6e0de0c60dae340d95740d1ec40c85980c5c5e0c48260c207a0b9d2a0b683c0b14140b03d20ae3de0ab5460a79860a4e620a249e0a098009e1de09aee2099628096628092cba09219208eb5608e0ca08c1ba08ad7c088fcc08696e0856be084d86083b5208068607e4c607d45007b42e07a47e078d6e0760e60759ae071b1207071e06e6d206d3fc06c18e06bb8006a994068c86067b8e066aee06657806554806456a063b000635da06179e05ff4805fa8205f10c05e31205d55a05d0d405b64805ada405a0e0059032057be0056c080558ba0549aa053e960533b0052c84051e68051406050d3004ffbc04f91c04e27804d2c604c07604bd7604aeae04abc404a5fc04a31c0494f60481b6047c540479a8047458046224045d0c045a8404557c043d06043842042eda042354041a480415d2040f320408a603f9b403f58203ef4803e92203e10e03db1403cf5603cb7c03c5c403c3e003ba8603b8ae03b32c03aa2603a85c039f8a039dca03989803895a038608038462038118037c38037764037108036c540367ac035702035586034e3003486803414a033d140338e803336a032b4e0328a40324ac0320be031f72031b900313ec030daa0302a603017002ff0a02fb7802fa4a02f6c402f46e02f34402f0f402ea1c02e8fa02e59c02d31402cfe802ccc402c89c02bf7002ba7202b39402b1a402b0ac02aec002abe402a81c02a63c02a54c02a284029d0202987e0297980295d00294ec029326029084028b4c02862a0282ca027dca027b520279b002774002740602726c026f40026dae02683a0266b00264640263a202621e025fda025f1a025cde02592c0251ea024fc6024e5a024da40245480243ea02433c023fd8023bd4023b2a0237de023542023350023164022f7a0229ce0227f20226b402261802226c021f68021bd40219780214d20210ce020f1c020dfc020d6c020c4c020bbe0208f80205ae02040e02027001fda401fd1c01f8ee01f86a01f2ca01f14601ef4601edc801eccc01ec4e01eb5201e95e01e7e801e58001e50601e2a401df5a01dd0801dba601d8e801d87201d78c01d71801d4d801d22e01d1be01ce3e01cdce01cc8201cba601cb3801c91601c76601c3a201beb601bde801bcb201bb1801b7ec01b78801b6c001b53001b21a01b1b801b0f401af7001ae4e01ad2e01ac6e01aa3401a9d601a5d201a4be01a46201a34e01a29801a186019f10019e04019d52019cf8019bf0019b3e019a3801982c01972a0196280193d201932801922c019036018ee8018df2018d4c01892c01865e0184d20183980182fc
def trace31_131 : List (ℤ × ℤ) := [(29472, 3246320), (59521, 1638461), (89601, 1088901), (119684, 491151)]
def qs31_127 : List (ℕ × ℤ) := unpack 341 0x1e44f81cf1981c86fc1a9cda1a429e1941b21853b217be8816ebb616270815e85e14c2bc148baa1420de13ed1412caf811c8161177de1150d01104b61097581074180fcc480f6ddc0f13c00ebda80ea1d00e50ac0e1c820e02fa0d888e0cea900cc0080cab2e0c82400bfad00bc4360b6d660b5ca20b3bae0b0b9e0acdfa0aa17c0a76660a5a6e0a318c09fcf609e37409b1f00976b4096b3209334009286009085408f37408d4d408ad420899fc089078087db008473c08246c08137007f24c07e21e07ca54079c640794f207545e073fc8071e78070b0a06f80806f1c806df4c06c15206afd4069eae06990a0688580677fa066d3e0667ec0648bc062fa4062ab60620f406128a06046205ffba05e45605db6e05ce4205bd0c05a8180597c00583d605744e0568e0055da205563c0547ae053cf80535ec05280a0521360509da04f9aa04e6c604e3ae04d47004d16e04cb7604c88004b9e804a60c04a07e049dbc04984204857c04803a047d9e04786e045f32045a480450960444b2043b5e0436c2042fec04292c0419c004156e040f020408aa04005403fa2a03ee0e03ea1603e43003e23c03d89603d6ae03d10203c7b203c5da03bcc003baf403b59603a5de03a27003a0be039d5a039852039356038cc80387ee0383200371f00370680368d60362e0035b880357300352e4034d380344dc03421c033e040339f60338a00334a0032cbe032648031aec0319ac03173403138403124c030eaa030c40030b0e0308ac03019c03007002fcf802e9dc02e69602e35602df0e02d59802d07202c95c02c75c02c65e02c46202c16e02bd8602bb9802baa202b7c202b21402ad6c02ac8002aaa802a9be02a7ea02a530029fd0029a8602970a0291e2028f54028da4028b200287ce0286280282e2028142027ba2027a0c0277ae0276e402755402730002723a026fea026c1a02649e0262680260f202603602579802562e02557a0251fa024dd6024d260249c002471002450e024312024118023b4002395402380e02376a0233a2023086022cd6022a6602259a022176021fb6021e8c021df8021cd0021c3e0219600215fc02144e0212a2020db0020d260208d602084e0202800200f001fee001fd5601fc5001fbce01facc01f8c801f74601f4cc01f44c01f1d801ee7401ec0e01eaa001e7cc01e75401e66601e5ee01e39e01e0de01e06a01dccc01dc5a01db0401da2001d9b001d77c01d5be01d1dc01ccc801cbf201cab401c90c01c5c801c56001c49201c2f601bfc601bf6201be9801bd0601bbdc01bab201b9ee01b7a201b74001b31c01b1fe01b19e01b08401afc601aeae01ac2201ab0e01aa5601a9fa01a8e801a83201a72401a50801a3fc01a2f201a08a019fdc019ed6019cd0019b7a019a7a0199d001958e0192a8019112018fce018f2e
def trace31_127 : List (ℤ × ℤ) := [(29754, 3322327), (60059, 1705075), (90376, 1103582), (120690, 716796)]
def qs31_113 : List (ℕ × ℤ) := unpack 342 0x23175222050420879a200fc81de8ec1d83821c62c21b57461aafa019c2b018e5a4189f3617553417174e169f46166512151f0413fc0e13a1e813760413207c12a590127df211c15811573a10f1f41091321071e41016b40fdc120fbf620f35ca0e843a0e546e0e3cfc0e0efe0d76c40d39660cd7d80cc5000c9ff40c69f00c24aa0bf2aa0bc23e0ba2cc0b74da0b39c00b1d160ae5700aa2de0a95ee0a570e0a4ad40a26d00a0f5a09ecf009c07409aacc09a01a098b00094dcc0926ac09139608ee5608dc2608c16a088dca08856a083cd60825b408004207ea6e07d51007ce0a07b9420797940783ea0770a4076a4e07578a07452407391407331a07100c06f3d806ee4e06e35606d32206c33a06bdfe069f3606953206866406730e065b800649240632c206214c0614740607d005ff8005ef2605e31c05db3005cb9605c3ea05a9a805977805823c057ec2056d9e056a3e05638a056036054fce05397e0533400530260529fe0514e4050efc050c0c05063804e9dc04e45604d97004cc1204c19604bc6a04b4ba04ad24049bd00496f4048fbc04889c047f3e047850046ab404663c045f9a045d6a04529204506e044a0e043f96043d8404334a043144042b3c0419900415b80413ce041000040a580404be03fd6003f7ec03f28603df3403dd7c03d4fa03ce4603c60603c12403bc5003b5f003ac8a03a97403a4da03a04c039eca039a4c03916e038a2e037d68037c0203793a0375160373b8036fa0036cec036b940368e60360f4035fa6035bbe034644034296033ef0033a20032f7e0329b40321be031f7e031e60031c260318d4031472031244031130030df603079403025803014e02ff3c02fe3402fc2602f91802f30c02ed1a02e92e02e36402e08602dea002dbcc02d81002d63602d28802d0b402ca6202c89a02c5f002c51002c34c02c0ae02bfd002bd3602b8ee02b08402ae0802ac6402ab9202a1e002a04a029f80029b920296ea029626029252028f4c028d0c028ad0028898028206027fdc027e6e027db80279780275f80271d2026f160269b002650c0263120261c402611e025fd2025f2c025bf4025824025642025462024ed2024e3602495e0248c402423e02407e023e2c023c70023b4c023ab80239960237520235a20232d6023248022f86022bb602290402276a02243c0223b40222a8022222021f88021c72021bee0217e002175e0215de0214de0214600211e6020ff0020b940205e00204f00203880201ac01fe0001fd8c01fca401fad401f74001f6d001f5ec01f42a01f2da01f18c01f0ae01ee1a01edac01e90401e7c201e75801e61a01e54601e40a01e12e01dff601df2801dec201dd8e01dcc201db9001d93201d80601d6da01d42601d36201d23c01cff601ce7401cd5401cc9601c7ce01c48c01c2c201c15601c0a2
def trace31_113 : List (ℤ × ℤ) := [(30070, 3526159), (60657, 1810976), (91241, 1249191), (121810, 826001), (152365, 509031)]
def qs31_109 : List (ℕ × ℤ) := unpack 343 0x28e2ce2460fc23449e21b934213cfc1f01e81e98c61d6d6e1c58201baa541ab4b219cf8819868618306617f03a1773cc17377615e57214b7ce145a58142cd613d42c1354bc132bac12682411fa22119124112cd6110c6210adda1071121053520fc4ae0f0c9a0edb0c0ec2c00e93100df5420db5a40d507e0d3cf60d16900cde900c96be0c62e80c30b40c101e0be07c0ba3360b857e0b4bce0b06ca0af9600ab8320aab840a86300a6ddc0a4a2e0a1c120a059c09fa8809e4a609a534097ca40968da09423c092f620913ac08de2608d578088a3a08723e084b6c0834cc081ea408175c0801d207dee607ca8407b68a07aff6079c84078970077cee0776bc075266073528072f6c07240c0713400702c206fd5406dd6c06d30a06c3b206afa406973a068430066cfc065ae2064d920640780637da0626e6061a6a06123406020805fa1205deda05cc0005b5fc05b26205a09e059d1e05962a0592b60581b6056a9205641a0560e2055a820544a0053e80053b7605356c05180405124c0506fe04f92404ee4404e8e804e0f004d91404c71c04c21204ba9604b33404a97c04a24e049432048f920488b204866c047b2e0478f604725a04678004655a045abe0458a6045268044014043c18043a1c04362a04304c042a800422dc041d3404179a0403940401cc03f8fa03f20803e97a03e46a03df6803d8cc03cf0e03cbda03c71603c25c03c0cc03bc2403b2f403ab6e039e30039cbe0399dc039592039426038fe8038d1a038bb60388ee0380b2037f56037b4a036506036136035d6e035870034d6c03476c033f2a033cd6033bac03395c0335ec033160032f20032e00032aa803240a031e9c031d88031b64031a52031832031506030ec203089603048802fe8602fb8e02f99602f6a802f2c802f0dc02ed0c02eb2802e49a02e2c002dffe02df1402dd4202da8a02d9a402d6f202d28202c9ca02c73602c58002c4a802ba9c02b8f602b82402b41202af3e02ae7202aa7c02a75802a50402a2b202a0660299960297580295dc02951e0290b6028d160288ca0285f402805c027b8a02798002782402777802762002757402721e026e2c026c36026a440264800263de025ed8025e3a0257760255a602533e025172025042024faa024e7c024c22024a6202477e0246ec02441002401a023d50023ba602385a0237ce0236b802362c02337a023046022fbe022b8a022b0402297602286c0227e8022558022350021eca0218e00217e80216740214860210b802103e020f4e020d6e0209b80209420208580206840205280203ce0202e802003a01ffca01faf601f9aa01f93a01f7f001f71401f5cc01f2d601f19401f0be01f05201ef1401ee4001ed0401ea9001e95801e82201e55401e48801e35801e0fc01df6c01de4201dd7e01d88801d52801d34e01d1d401d118
def trace31_109 : List (ℤ × ℤ) := [(30400, 3575750), (61277, 1895818), (92136, 1340943), (122970, 957560), (153779, 532772), (184551, 157188)]
def qs31_107 : List (ℕ × ℤ) := unpack 344 0x2b2dba29a672250f0e23ed60225a9221dc081f96481f2b2e1dfa3e1cdfc01c2eb41b347c1a4b0a1a00aa18a4261862c617e40417a68e164e38151af014bbbc148d6014330e13b13c13876612c03812502811e534117f04115df610fda810bfbe10a1701010220f549c0f22220f09600ed8ce0e380c0df73c0d90340d7c4e0d55300d1c240cd2fc0c9e2c0c6b0a0c49d60c19500bdae60bbca00b81dc0b3b8c0b2de40aeb7c0ade940ab88c0a9fc40a7b6c0a4c720a35920a2a480a13fe09d35a09aa080995e2096e8a095b56093f1a09089408ffbc08b316089aa808731e085c1008457e083e1408282208049007efcc07db7207d4c007c0ee07ad8207a0c4079a740775700757a60751ce07463807351c07244e071ec606fe4606f3b206e41006cfa406b6c406a35e068bbc06794c066bba065e6206559c06445606379e062f40061ec80616ac05faf205e7bc05d15005cda405bb8c05b7fa05b0e605ad62059c1005847e057de6057aa0057420055dd6055798055480054e58053064052a90051f0c0510f00505dc05006604f84804f04604ddf804d8d604d13804c9b004bfcc04b87a04aa1c04a564049e64049c120490a0048e5c0487a0047c92047a62046f94046d7204671604546c04505c044e56044a50044458043e6e0436a60430e4042b300416ca0414f8040bfc0404e803fc3203f70a03f1f003eb3603e14803de0403d92a03d45a03d2c203ce0203c4a803bcfe03af8003ae0603ab1603a6b803a54603a0f4039e18039cac0399d8039176039014038bf4037544037162036d88036872035d3a03571c034eb2034c54034b240348ca0345480340a8033e5c033d380339ce033312032d8a032c72032a4203292a0327000323c6031d6203171a0312f8030cda0309d40307d20304d60300e402feee02fb0c02f91e02f27202f09002edc002ecd202eaf602e83202e74602e48802e00202d72002d48202d2c402d1e602c7aa02c5fc02c52802c10002bc1602bb4602b73e02b40c02b1aa02af4e02acf602a60602a3be02a23a02a17a029cfe02994c0294ea029208028c5402876c0285560283f60283460281e6028138027dd20279cc0277ce0275d2026ff4026f4e026a3002698e0262ac0260d2025e5e025c8a025b54025aba0259860257220255580252660251d0024ee6024ae00248080246560242fa02426c0241500240c2023e02023ac0023a360235ec0235640233ce0232c002323a022f9e022d8a0228f00222ea0221ec022070021e7a021a9a021a1e021928021740021378021300021212021036020ed4020d72020c880209ce02095a02047002031c0202ac02015c02007c01ff2e01fc2801fae001fa0601f99a01f85401f77c01f63a01f3ba01f27e01f14201ee6601ed9601ec6001e9fa01e86201e73401e66a01e15c01ddec01dc0a01da8a01d9ca
def trace31_107 : List (ℤ × ℤ) := [(30737, 3654600), (61905, 1920895), (93046, 1347496), (124152, 1079539), (155220, 547937), (186257, 329206)]
def qs31_103 : List (ℕ × ℤ) := unpack 345 0x2db1a22cdb002b4484267f7c25528e23b01c232ca620d05020610c1f24461dfed01d46e41c42f41b50701b032c19992019553618d1881891ae172bf815ecc41589dc1559b414fbe014750414498e137aa413063812971c122cf6120a9e11a6941166421146c610afd40fed060fb8960f9ede0f6c680ec5680e82160e170c0e02600dd9be0d9e7a0d527a0d1b9e0ce67e0cc4020c919a0c50c20c31500bf4420bab380b9d080b580c0b4aa20b23200b09620ae3a00ab2d40a9b100a8f560a782e0a350a0a0a1c09f52c09cc4e09b85c099b0809626409593409099408f03208c71e08af2c0897ba08900608793a085446083eb408298e08229a080e0407f9d607ec9807e60c07bf9607a0a4079a92078e8a077cc2076b500765900743cc0738d007289207135a06f98406e55e06ccd006b9a806ab90069db40694940682a206756e066cbc065ba0065334063666062272060b2606075605f48a05f0d405e97a05e5d205d3d405bb5805b47e05b11805aa58059330058cb605897e0583180563fc055dec0551f605434e0537cc05321e0529b2052160050e5c05090605011c04f94a04ef0204e76804d87a04d39404cc4e04c9e604be0204bba804b4aa04a92e04a6e8049bae0499760492da047f78047b3e0479240474f8046ec40468a004608a045a8e0454a2043f70043d8e043438042cde0423d0041e7604192804122a0407dc04047803ff6c03fa6c03f8c403f3d603ea1e03e22803d42403d29c03cf9003cb0403c98403c50803c21003c09603bda603b4ee03b37e03af360397a603939c038f9c038a54037eac037852036f94036d1e036be20369700365cc0360fe035e9c035d6c0359e00352e0034d22034bfe0349b80348980346560342fc033c5a0335d4033188032b2c0328080325f40322da031ec0031cb80318ae0316ae030fbe030dca030ade0309e60307f803051803042403014c02fc9802f35e02f0a402eed602edf002e34e02e19002e0b202dc6202d74602d66e02d23e02ceec02cc7402ca0002c79002c05c02bdfc02bc6a02bba202b6f802b32202ae9602ab9602a5aa02a090029e66029cf8029c42029ad4029a1e02969802926a029056028e4802882e02878202823202818a027a620278760275ea0274040272c20272220270e2026e66026c8c02697c0268e00265da0261aa025eb6025cf20259760258e20257bc02572802544e0250ea02505a024be6024b5a0249b202489a024810024558024332023e6802382602372002359602338c022f84022f04022e06022c0a02281c0227a00226a80224ba0223480221da0220e6021e12021d9a02187e02171e0216a802154a021462021308020fe4020e90020dae020d3c020bea020b0a0209bc0207220205d802049002019a0200c201ff8001fd0001fb5a01fa1e01f94e01f40e01f07c01ee8601ecf601ec30
def trace31_103 : List (ℤ × ℤ) := [(31084, 3717062), (62560, 2144709), (93989, 1221124), (125377, 1070694), (156723, 830182), (188038, 524299)]
def qs31_101 : List (ℕ × ℤ) := unpack 346 0x30688a2e99442dbe622c1fdc2742a4260fc024650423def62176a82105301fc2241e96de1ddb4e1cd2381bdae61b8c1c1a1ae419d5a2194f58190e3a17a170165be815f70c15c5f015663e14dcb814b06613dd621366a812f55a12891812661412000e11be76119e5c11046c103dc21008480fee0e0fba980f104a0ecba00e5e7a0e49660e1ff40de3840d96040d5e100d27e40d04b80cd1500c8f300c6f1e0c30dc0be6600bd7e60b918e0b83e00b5b960b41560b1ad40ae9100ad0d40ac4de0aad420a68c80a3d020a27a809fdfa09e9a209cbb80991f6098898093764091d8208f39e08db3208c34a08bb6e08a42e087e8008687e0852f0084bd80836da0822440814c4080e1607e6de07c75007c11e07b4d807a2b80790ec078b0e0768a0075d6c074cdc073738071cde07085206ef4806dbc006cd6006bf3e06b5f006a3a406962c068d4e067bdc0673440655e406418a0629ca0625e60612ba060ef20607720603b805f15e05d86605d16a05cdf205c71005af7205a8d805a590059f0a057f4e057922056cee055dfc055240054c760543de053b620527fc05228c051a7a05128005080605004404f10a04ec0c04e4a004e22c04d60c04d3a604cc8404c0ce04be7e04b30a04b0c804aa0a0496440491f6048fd2048b9004853c047ef80476ba0470a0046a960454fa04530c0449880442080438ce043356042dee0426ce041c4a0418d40413b0040e98040ce80407e003fdf603f5d803e78e03e5fe03e2e003de3e03dcb603d82403d51c03d39c03d09c03c7ba03c64203c1e403a9dc03a5be03a1aa039c460390620389e8038100037e7c037d3c037abc03770603721e036fb0036e7a036ade0363ba035dde035cb4035a6403593c0356f0035384034cc203461a0341b8033b3c0338080335e80332c0032e92032c7e032860032656031f44031d44031a4a03194e03175603146803136e031086030bbc03025202ff8c02fdb402fcc802f1f202f02a02ef4802eae202e5ae02e4d002e08a02dd2802daa402d82402d5a802ce4e02cbe202ca4802c97c02c4bc02c0d202bc2e02b91e02b31402ade202abae02aa3802a97c02a80802a75002a3b6029f72029d56029b3c029504029456028eea028e3e0286f20284fc028264028074027f2c027e88027d42027ab80278d60275b6027518027202026dbc026ab80268ee02655e0264c802639c02630602601c025ca8025c1402578a0256fa02554c02542e0253a00250dc024eaa0249c802436802425a0240c8023eb4023a98023a1602391202370c02330c02328c023190022f96022e20022caa022bb00228ce02285402231e0221b6022140021fda021eee021d8c021a5a0218fe0218160217a402164a02156602141002116a02101a020ecc020bc4020ae80209a002071402056602042402035001fdf401fa5001f85001f6ba01f5f0
def trace31_101 : List (ℤ × ℤ) := [(31438, 3741929), (63227, 2179481), (94950, 1385924), (126626, 1102923), (158260, 854941), (189868, 539854), (221463, 191480)]
def qs31_97 : List (ℕ × ℤ) := unpack 347 0x3367183267923085322fa1482df1aa28e11a27a18e25e53a2559a422d7ec2261c62111661fd9ca1f167e1e027a1d00f61caeea1b2e781ae65c1a5a8a1a16bc189ae61747f216deec16abca16482815b8f4158ace14af1614337813bd7e134cc613284e12be141279c612585a11b81010e93610b1881096381060a40faf500f67d20ef62a0ee0380eb5100e76240e25700deb2e0db2c60d8e260d58a00d13c60cf2620cb18e0c64000c54ee0c0bae0bfd700bd37c0bb8260b90100b5c3e0b43020b368e0b1df80ad6ac0aa9160a92dc0a67760a52480a332209f6fe09ed3c0998b0097dbc09521e0938b0091fcc09179c08ff6808d82a08c14208aace08a36c088d90087822086a1408631e083a4a08196e0812fa08063207f35207e0ca07dab007b6d607ab2c0799ec0783660767f407529007387e07242607153007067806fcc806e9ba06dbb406d27806c04e06b75c0698c6068396066ada0666cc0652d6064ee806471806433806301c06161c060ed6060b3a06040e05eb7805e49605e12c05da6205b95805b2e805a6360596a4058a6c058466057b7205729c055e6c0558c205505a05480c053d220535100525360520020518480515ba05091a05069c04ff2e04f2fc04f09204e4a804e24c04db4804c6b004c23604bffa04bb8c04b4f404ae7004a5da049f7e0499340482b40480b40476ca046efc046560045fae045a0e0452a20447ae044414043eba04396c0437aa04326c04281a041fa60410c6040f24040be804071404057c0400b803fd9203fc0003f8e203efa203ee1a03e98e03d08803cc4003c80003c26403b60203af4403a5fc03a35e03a210039f78039b9a03967e0393f60392b4038ef0038782038168038032037dca037c96037a320376a2036f980368aa03641a035d5a035a040357ce035482035028034e000349b603479603403a033e26033b0c033a040337f80334ea0333e80330e2032be4032216031f32031d48031c52031108030f2e030e420309b003044203035e02feea02fb6402f8c402f62a02f39402ebec02e96802e7be02e6e802e1f602dde202d90e02d5de02cf9402ca2a02c7de02c65a02c59602c41402c35202bf9402bb2402b8f002b6c002b04602af9002a9ec02a93802a1a0029f94029ce0029ade0299880298dc0297880294e60292ee028fae028f08028bd202876002843c02825e027eaa027e0e027cd4027c380279300275960274fe027044026fae026dee026cc4026c3002694e0267060261f0025b4c025a3402589202566802522002519802508a024e6e024a440249c00248b80246aa02452202439e02429c023f9a023f1a0239ae0238380237bc0236480235520233e002308c022f22022e32022dba022c54022b66022a020227400225e202248402215e02207a021f24021c7c021abc02196e0218900212fc020f32020d1c020b76020aa2
def trace31_97 : List (ℤ × ℤ) := [(31808, 3817834), (63916, 2292987), (95946, 1491980), (127927, 1126462), (159866, 868053), (191787, 537293), (223689, 600592)]
def qs31_89 : List (ℕ × ℤ) := unpack 348 0x3a555a3805ee36ef7234e1b633e9503212e42c8dca2b3184294d4028b51e25f9b62578f2240a5622b6b821e1dc20b5081f9c601f42f41d9ff41d515c1cb8f81c6f121ad118195fac18ed3618b57a1848e217acd0177a84168b0e1604521583bc1508e214e126146d5e1422ee13fe7e134fce126e5a1231aa1213e811d98211183c10ca52104e7410368610077e0fc2ea0f6af60f2b780eedfe0ec6120e8bbc0e40b40e1c4e0dd5a60d811e0d70b20d20de0d11580ce39e0cc5d40c9a220c61a80c46280c38960c1dc80bd0140b9e660b862c0b56e00b3fca0b1dd80adc4c0ad1aa0a75820a58240a289a0a0ce209f1c009e8d609ce7409a3b0098ab8097240096a34095262093b06092bb409241e08f79e08d3ce08ccc608bed808aa46089614088f6e08685a085ba20848d608304808126207fb1007dea607c87a07b82c07a820079d920788ce077984076f76075ba80751e807309407197c06fe8606fa1c06e45a06e01006d78c06d35406be8006a22a069a3c06964c068e7c0673b0066c30066878066112063d0e06360c06283406173c0609ec06035a05f99a05eff805d9f605d3cc05caa205c19605b5b005ace4059b9c0595f2058d86058abc057cfa057a420572280564de05623e0555400552ae054b08053498052fb6052d48052872052144051a280510ce0509e005030604ea8004e85004dd8404d50004ca8804c45404be3204b61a04aa2c04a64004a068049aa00498b60493000487c0047e8a046e52046c8c0469040463c4046206045cd40459660457b004544a044a3404488a0443960428500423a4041f020418e6040b6804040e03f9f003f71603f5aa03f2d603eea003e90e03e64c03e4ec03e0d203d8ba03d21403d0c203ce2003ccd203ca3603c65403bea803b71a03b22203aac603a72403a4ba03a124039c66039a0a03956003930e038b080388c4038564038444038208037eb4037d9a037a4e0374de036a300367080364f20363e603579a035596035494034f960349ae0348b40343da034002033d26033a5003377e032f28032c6a032a980329b003244a031fda031a9603171c031042030a5c0307dc0306340305600303ba0302e802fed202f9fc02f79602f53402ee2402ed5e02e73802e67402de2c02dbf402d90002d6ce02d55a02d4a002d32e02d04e02ce2802ca9e02c9ea02c66a02c19002be2602bc1c02b81202b76802b61202b56802b21a02ae2e02ad8802a86202a7be02a5d402a49002a3f002a0cc029e4e0298c4029186029056028e8e028c320287880286f40285cc028380027ef6027e66027d46027b0a0279600277b802769e0273560272cc026ce2026b4a026ac402692e0268220266900262f002616402605e025fdc025e54025d52025bce0258cc02574e0255d202526402516a024ff6024d12024b2a0249bc0248ca0242b8023e96023c50023a8202399c
def trace31_89 : List (ℤ × ℤ) := [(32210, 3950957), (64669, 2467782), (97026, 1576572), (129342, 1233312), (161623, 859995), (193895, 685872), (226142, 847319), (258386, 461771)]
def qs31_83 : List (ℕ × ℤ) := unpack 349 0x442c3a3e8cde3c12b23ae81438b45637a9fc35b1902fc64e2e50dc2c49942ba67228b87c282e6a26a54c2539222454e423125021e55e21857c1fc4301f6fea1ecc821e7d441cc15e1b353c1aba801a7ebe1a0a4c1962f2192d02182c3c179bc41711e2168e2816638a15e76415979215708214b53013c37013825e1362741323d612549812010a117c3811629011302210e6981088481044341002480fd77a0f98ec0f48760f21700ed5ac0e7b080e696c0e13d20e032c0dd2260db2340d83580d46ca0d294c0d1abe0cfe020caab00c756c0c5b700c28b80c0ff80beb900ba5480b99e20b37100b17920ae4980ac6e00aa9c80aa0380a83f00a56140a3b4e0a21100a187009fee409e5d809d56a09cd48099d9009772a096fa00960b0094aa20934fa092dd80903f208f64e08e22808c7d208a7c2088ec208704a0858840847060835d2082a8208143c0803d807f91007e3d407d96007b5a0079cde077ff6077b380763e6075f4c07562c0751a4073b4e071cec07146c0710340707d206eb1606e30c06df0e06d72006b08206a8fe069a260687f40679ae0672a206682c065dda064640063fa20635d0062c1c061f5a0615ec06036405fd5005f44805f14c05e28a05dfa005d6f205c8b005c5e005b7f205b53005acfe0594ee058fb0058d160587e6058034057894056e8c05671e055fc605457a05432205378c052e6c052332051c8c0515f8050d4a05008004fc4a04f60804efd404edc604e7a804db9804d1b604c05204be6c04baa204b50004b32204ad9204a9e204a80e04a4680499980497d004927e04754004703e046b460464ba045640044e60044386044078043ef2043be804376404316c042e76042cfe042898041fe80418c804175e04148c04132604105a040c300403f403fbdc03f68803eea403eabe03e82803e44e03df3803dcb203d7b003d53403cc9a03ca2c03c68c03c55803c2f403bf6203be3403baaa03b4d603a96203a60003a3c203a2a403957403934a039236038cdc03868603857a038046037c2803791803760c037306036a14036724036530036438035e6e0359ac03540603504e0348f40342a0033ff2033e2a033d48033b84033aa2033642033110032e7e032bf003246003238a031cf2031c200313400310dc030db4030b5a0309ca03090203077603046003021402fe4602fd8602f9c402f49202f0e802eeb802ea6402e9ac02e83e02e78802e3fe02dfc802df1602d99002d8e002d6d602d57a02d4cc02d16e02cec202c8d202c10e02bfc802bdde02bb5802b65802b5b802b47c02b20602ad2602ac8c02ab5802a8f202a72a02a56202a43402a0b002a01c0299c402981002977e0295cc0294ac0292fe028f1a028d72028c58028bcc028a2a02891402877402843a0282a202810a027d5c027c50027ac00277a802759c027414027310026c8e02681e0265b00263c00262ca
def trace31_83 : List (ℤ × ℤ) := [(32635, 4030153), (65469, 2681652), (98192, 1674107), (130875, 1368154), (163533, 877906), (196177, 1074801), (228809, 446833), (261438, 973291), (294040, 278460)]
def qs31_79 : List (ℕ × ℤ) := unpack 350 0x4ccd60479fe241b7a63f1d5e3de3a23b93583a7b8038698a32318e30a9342e87a22ddc3e2ac84e2a373e289a3a271b9e262bd224d8ea239cba2337fc215ff2210768205bba2008781e36181c95e81c14f61bd62c1b5bd61aac021a735819659218cdc8183cea17b2841785be17035016af7216866815c19a14c39c147f3e145db8141bee13423012ea6a125edc1243ea120eee11c1aa115e9411170c10d1ca10a4d2106318100e900fe58e0f95f60f36bc0f243a0eca4c0eb8ce0e854c0e63ba0e32820df2e20dd3e60dc49c0da66a0d4ee00d16e80cfb9c0cc6540cac520c86140c3c3c0c30400bc8700ba75a0b71ca0b52900b34000b29f40b0c3c0adc0e0abfec0aa45c0a9b4c0a80740a66240a54e20a4c560a1a3409f1da09e9f009da3e09c31209ac5009a4d20978ce096a7a09554c0939a40917f208fdae08ddac08c4b208b25208a03e08945a087cf6086bbc086068084a18083f1e08199007ff8a07e12c07dc3207c3b007bedc07b54407b08207990a07791e077030076bc20762f40744c4073c5207381e072fca07073806ff5206efba06dc9c06cd9c06c63606bb3806b0600697940690a006864e067c1c066eb60664cc065156064af2064176063e54062ed2062bc20622a20613aa0610b406021205ff2c05f68e05dd4805d7c605d50a05cf9805c78005bf8005b4f605ad2605a56e0589ce058758057b2c0571960565ca055ece0557e4054ec6054156053cea053656052fd2052daa05273c051a8e05102e04fde804fbea04f7ee04f20404f00c04ea3404e65604e46804e09404d53804d35804cdc204af0a04a9c604a48e049dac048e78048630047acc0477940475fa0472ca046e0c0467c60464aa04631e045e80045560044de2044c660449700447f60445060440a6043802042f7e0429e604219c041d82041acc0416c0041168040ec204097e0406e203fdd803fb4a03f77c03f63a03f3b603eff603eeb803eb0203e4e003d8d803d54a03d2f003d1c403c3e803c1a203c08003bae003b43803b31e03ada803a95403a61c03a2ea039fbc03965603934003913403902e038a1a038518037f2a037b42037388036ce4036a1203683403674403656a03647c035fe4035a700357bc03550e034d1a034c3a03454c034470033b1c03389a0335480332d003312c03305a032eb8032b7a032910032514032448032056031ae00317060314bc031030030f6e030dee030d2e03097603050a03044e02fe8002fdc802fba202fa3602f97e02f5f602f32802ecea02e4c202e36a02e16802dec002d98002d8d802d78c02d4f602cfd802cf3602cdf202cb6c02c98c02c7ae02c67202c2c002c22402bb7a02b9b002b91602b74e02b62002b45c02b04402ae8802ad6002acce02ab1602a9f002a83c02a4da02a32c02a180029da0029c88029ae40297a402957c0293e20292d0028bf80287500284c20282ba0281b8
def trace31_79 : List (ℤ × ℤ) := [(33081, 4161520), (66306, 2788341), (99424, 1781305), (132503, 1116800), (165562, 1307216), (198609, 902169), (231659, 409004), (264692, 1238678), (297704, 567936), (330735, 317530)]
def qs31_73 : List (ℕ × ℤ) := unpack 351 0x5752b6531d604d82f2471e6a444d5e42f9d84078e23f4a0a3d0c843651b034a916325aac31a1322e4c802daf822bf08c2a527e294efc27e038268a0c261d06241e3023be6023049422aa7c20b1c61eef621e63d41e1fe21d9b7e1cdd361c9fe41b7bf21ad7ae1a3aea19a5221974b018e788188cc618605c178b60167884162e86160a3e15c30c14d76a14786c13e16613c43c138ae413374812cc0c127ea41233b012030611bbe611606a11340a10dde61076d81062d21001800fee920fb6d40f92800f5d3c0f18600ef6d80ee64c0ec5a20e66e40e2a540e0cc80dd31e0db6fa0d8d960d3dac0d30b60cc05c0c9c8e0c62980c40ce0c1fba0c14da0bf4b20bc08e0ba21c0b84480b7a780b5d6c0b40f20b2e440b25060aeec40ac31a0aba880aa98e0a90780a77da0a6fbe0a401a0a30980a19ae09fbbe09d74a09badc099838097d3009694e0955be0948e0092f8e091cec0910a808f88408eca208c3fe08a7d60886f80881960867100861d408577408524c0838e808165c080cb20807e607fe6007ddb407d49007d00607c700079b1a07928c0781ac076cfe075cc20754c00748dc073d1e07224a071ac4070f9807049006f60e06eb5606d64406cf5a06c51806c1b206b0ec06ad9a06a3ba06938606905206807c067d5a0674080658ac0652b8064fc00649dc06411a063872062d0a062496061c3c05fe5605fbac05ee8005e42005d75c05cfcc05c85205be7405afe805ab2005a402059cf4059a9e0593aa0585f2057ab60566f20564c805607a055a120557f205519e054d6e054b58054734053ae80538e20532d6051196050be405064004fecc04ee5804e56204d90e04d59204d3d804d06404cb4004c47804c11a04bf6e04ba6e04b08e04a87204a6d804a3a404a20a049ede049a220490c604879004818204788804741a04712a046cca046702046422045e70045b9e0451d6044f12044af40449960446de0442ce044176043d720436d00429ca0425f20423660422200413200410ac040f7204095c0402280400f803fb0e03f65e03f2e203ef6c03ebfe03e1d203de7a03dc4203db2803d49403cf2a03c8be03c48203bc2803b4f603b1ea03afe403aee203ace003abde03a6e403a0fe039e12039b2a03929003919e038a1e038930037f18037c600378c803761c0374560373720371b0036e2e036b9003673e03666203621e035c3603580a0355900350a4034fd2034e32034d6403495c0344940343ca033d82033cba033a660338da033816033442033138032a780321a4032030031e04031b240315740314c003135803108c030b02030a520308f403063a03043203022e0300d602fcd602fc2e02f4f802f30802f26202f07402ef2c02ed4402e8d602e6f602e5b602e51602e33a02e1fe02e02602dc7c02daaa02d8da02d4aa02d37a02d1b402ce2e02cbda02ca1e02c8f602c18e02bc8602b9c002b78e02b676
def trace31_73 : List (ℤ × ℤ) := [(33564, 4192191), (67213, 3096035), (100766, 1777508), (134282, 1612025), (167792, 1219942), (201287, 920870), (234788, 867801), (268275, 521211), (301737, 1135307), (335226, 324815), (368715, 714159)]
def qs31_71 : List (ℕ × ℤ) := unpack 352 0x61298e59c86c5574be4fb1e6491f464639ea44dcd44249ce41126e3ec4c237d9663624d633c5ca3307162f9a5e2ef8f62d2d682b83b02a78de28ffc6279ff6272fe02522a424c02224011a23a478219d8a1fce761f3efc1ef9201e71001dad5c1d6e501c42241b99401af8101a5e121a2c40199b20193dd019102418352a171a8e16ce7c16a92e165ffa156db4150c0a1470c21452c61417d213c1da13539813040212b6f21284e8123bc811ddba11b01a11578810ed9410d8fc1074ec1061761028261002cc0fcc060f853c0f62c20f51be0f30280ecec00e907a0e721a0e36d00e19e00def520d9d280d8fd40d1c520cf7800cbbe80c992a0c77280c6bfa0c4aea0c154c0bf6000bd7540bcd3e0baf620b921a0b7ee60b75640b3d9a0b10b60b07e60af6700adca80ac3560abb000a8a040a7a140a62840a43bc0a1e400a010609dd6809c19e09ad2c099910098bd40971cc095ea2095206093934092cfc09033408e64008c47608beec08a3a6089e4808939c088e500874340850ae0846c00841d008380408166e080d0808085c07ff1607d1f207c92807b7ce07a28a0791da07899c077d640771500755bc074dfe07428207372a072842071d3a07079207007606f5e806f26c06e12c06ddc206d39c06c2f206bfa806af6006ac2606a290068670068050067d44067736066e3406654c0659920650e406484c06298e0626d2061946060e9c06017c05f9b605f20405e7e005d8ec05d40005ccae05c56e05c30805bbe005adc605a23a058de6058bac0587400580aa057e7a0577fa0573ac057186056d420560a0055e8a055852053624053048052a7a0522d20511e60508b004fc0204f87004f6a804f31c04edd204e6d804e36404e1aa04dc8604d26004ca0a04c86204c51804c37404c03004bb5204b1b204a83a04a2000498c6049438049132048cb20486c00483ce047df2047b0a0470fc046e240469e80468820465b4046188046026045c040455340447d00443dc04413e043ff0043084042dfc042cba042678041f10041dd60417c20412f2040f5c040bce04084603fdd003fa6003f81803f6f603f03203eaa203e40803dfae03d71603cfb203cc8e03ca7a03c97003c76003c65803c13a03bb2a03b82803b52c03ac5203ab5a03a3a403a2ae03984e0395840391d2038f12038d3e038c56038a860386ea03843a037fca037ee8037a84037472037028036d9a03688a0367b4036608036534036110035c24035b540354de0354120351ae035018034f4c034b5e03483e03414c0338380336ba03348003318a032bb2032af80329860326a60320f4032040031ed6031c0a0319f20317e003167e0312620311b4030a4c03084c0307a20305a603045603025e02fdd202fbe402fa9a02f9f602f80c02f6c802f4e202f11e02ef3e02ed6202e91402e7dc02e60a02e26a02e00402de3c02dd0c02d56e02d04002cd6802cb2602ca06
def trace31_71 : List (ℤ × ℤ) := [(34061, 4240461), (68151, 3160015), (102165, 1956678), (136142, 1783326), (170126, 1097305), (204089, 1134257), (238060, 904648), (272024, 266793), (305962, 1149376), (339930, 649375), (373888, 363093), (407848, 381464), (441809, 412780)]
def qs31_67 : List (ℕ × ℤ) := unpack 353 0x69dd0a66f68a5f24a05a8ed05473ee4d7cd64a6b3848f94c463eee44f4f84284163b2ef839605836dd103612fa3271ea31c6de2fdfe22e1cbe2d01fe2b726429fd922986ca275a3426f1ce26276025c536239f4e21b494211c8820d2802042401f72ee1f301e1df2061d3f0e1c94401bf10e1bbc441b22781abf961a8f3219a724187baa182b0c18038417b5f216b536164db615a92a158964154aea14efd0147afa1426a413d4f8139ff213527612eec812be7012609411f04c11da7a117070115bd0111f1410f78010bd76107272104de8103be21018480fb1100f6f120f4ee20f100e0ef1640ec44c0e6d3a0e5f1a0de4b20dbdae0d7e860d59b60d35ac0d29d40d06ca0ccdfa0cacce0c8c4e0c819e0c61f80c42f20c2e980c24840be9660bb9d40bb07e0b9dfe0b82aa0b67d60b5f000b2b180b1a340b013c0ae09e0ab8e60a99ec0a742e0a56ba0a41100a2bc00a1dbc0a022609edd609e07a09c62c09b93a098cf2096e44094a740944980927b00921fe0916b009111408f56808cfc408c53e08c00408b5a208920a08881408832008794e084978084026082dc408173a08058c07fcd007efdc07e31007c5d607bda407b17807a5720795a60789f6077302076b7a07604a075c98074a500746b4073bf2072a4a0726cc07158c0712220707f806ea2a06e3ac06e07206da0806d07c06c70c06baa006b16c06a8500687bc0684d606767c066b30065d4606550a064ce206422406324a062d14062552061da4061b1806138406049205f85405e2ca05e06e05dbbe05d4c205d27205cb8e05c6fe05c4b805c03405b2d005b09a05aa040585ca057f96057970057150055f640555a0054830054466054284053ec20539280531c4052e1a052c460526d4051c1205133c05117c050dfe050c420508cc0503a204f97004ef6804e8ce04df0804da3404d70004d23c04cbee04c8ce04c29a04bf8604b4de04b1da04ad5e04abe004a8ea04a47e04a306049ea604976c04893c04850c0482440480e204708a046dde046c880465e8045e0e045cc2045650045136044d6a0449a40445e6043ad204372c0434c204338e042c6404267e041f7e041ae20411c80409f204069e04046a04035204012004000a03fa9e03f43003f10003edd603e47603e36e03db4203da4003cf4003cc4a03c86003c57603c38803c29003c0a403bcd203b9fa03b54403b45603afae03a93e03a4b403a200039ca2039bc00399fa0399180394b4038f7e038ea20387ca0386f00384680382ba0381e2037db6037a6803730c03696e0367d803657c03625a035c28035b620359da0356ce0350c6035006034e88034b9003495a0347260345b003415603409c0338c20336a40335f00333d803327203305c032b8a03297e03282203277403256e032414032212031e14031c18031a20031590031444031256030e80030bf6030a120308d00300be02fb4202f83e02f5d802f4a6
def trace31_67 : List (ℤ × ℤ) := [(34585, 4354729), (69159, 3258311), (103665, 2143631), (138151, 1661921), (172640, 1388822), (207113, 1147688), (241594, 902403), (276068, 502841), (310525, 887297), (345003, 969892), (379486, 364190), (413953, 800768), (448434, 443968), (482899, 456466)]
def qs31_61 : List (ℕ × ℤ) := unpack 354 0x7b37d47446b671173068805c6377185cc27a551c0251bd1c5026cc4d27be4bbd54490efa41013c3f051a3c428a3b649437682236ac4434956032a5de316f4e2fb8642e1ee82d9c722b391c2ac67229e81a297c4827204825054a245e4a240cfa236e8a228ad422417220e410201f7c1f63e01eb0a41e76a81dcdbc1d61201d2bf81c2d181ae4281a8b9c1a60301a0afe18f100187f5217ca9817a7b017631216ff02167eae16220c15c858158e1c1538fe14cb8414966a142f5213b400139c0a1327901310ea12ce3412a2bc1262fc12109611e87611d4a811ad8e113c2e10f3b410d05a108b581069a81038220fd8800fc8fc0f42880f17ae0ed2520ea9e20e824c0e754a0e4ecc0e10660debf80dc8460dbc880d99c60d77b00d61560d56460d15580ce1160cd6d60cc2840ca4800c87080c7d540c44520c31c40c16580bf2840bc6e20ba4de0b7b680b5b100b43440b2bdc0b1c760afe280ae7da0ad92e0abc4a0aae120a7d6e0a5bbc0a34680a2df60a0e380a07f609fb8a09f56009d6fe09ada609a216099c580990f00969d8095ee8095978094eac091a22090fe808fbb608e2f408cf8808c5f208b7b608a9aa08898e08808e0873300865fc0854a00847ca082e94082650081a060815f60801e207fdea07f21a07deb607dae007c7ec07c42e07b904079848079126078d9c07868e077c140771b60764100759f4074ff4072c2c0728fc07193a070cd006fd8806f47c06eb8806dfba06ce5206c89806c01206b7a206b4d806ac84069c1a068ea8067700067468066f4206679806650c065d7a0658780655fa06510206424c063fe00638a40610da060a0a06034805fa5c05e6ac05dbf405cd3205c90805c6f605c2d405bcae05b49005b08805ae8805a88c059cbc05930805911a058d46058b5c0587900581e40576b2056bae05646c0559b00554620550de054ba20544b6054146053a76053714052b60052812052324052182051e400519640517c80512fa050b0a04fb7404f6da04f3ce04f24a04e05604dd6404dbee04d4a604cc0604ca9a04c38604bdea04b9c004b59c04b17e04a55404a152049eac049d5804957a048efe048750048240047840046fa4046bfe04699204685e0465f60464c4045ece0457c00454400450c604467a044558043c5e043b42042f2c042bee0427a004246e04224e04213e041f22041af00417ce0412a404119c040c8004057004007203fd7a03f79603f69c03f4aa03f3b203eee003e92603e83403e0b003dfc203dcf803db2003da3403d59e03d1fc03c9e803bf5803bd9a03bb0203b79003b0c203afea03ae3c03aae203a44203a37003a1cc039e8a039c1a0399b003981403934c0392820389e20387900386ca03847a0382f20380a8037b5e03791e0377a00376e00374a603732c0370f6036c94036a6603683c03633a0361ce035fae035b780358ae03569a035538034c5c034654034304034062033f14
def trace31_61 : List (ℤ × ℤ) := [(35161, 4352570), (70276, 3711943), (105346, 2500982), (140400, 1598986), (175456, 1394248), (210502, 1354546), (245555, 1152172), (280609, 800949), (315638, 285006), (350705, 990557), (385754, 1082778), (420801, 406618), (455859, 435993), (490911, 458062), (525967, 1005346), (561028, 540074)]
def qs31_59 : List (ℕ × ℤ) := unpack 355 0x8becf67f651c7837c074ec946c0b3866d63e5fe77257fe9454827052de5a4fc54a4e4e984b88fa4335584127fc3e4d7a3d67fc3948f43886b8365db2345d64331c4c3156822faf242f28422cb0322c39a62b53c42ae44a2873d226468e2599e42545d424a20423b696236ab622017e2136402074481fbaf81f7f041ed05e1e60141e29201d219a1bcd841b71fa1b45141aecfe19c9721953e818990e1874f8182e0617c6901741e416e21e16856016492a15f12a157ffa15491214de7c145efc14463413cdc813b65e13716613447413028a12ad5a1283dc126f641246f811d1c01186d0116242111aea10f81610c4e21062021051f80fc6f60f9aa80f52f00f29220f00340ef2c20ecaf60e8a720e64c80e3fe00e33bc0e0fcc0dec900dd5740dca020d86e00d50da0d46400d313e0d12360cf3be0ce9b60caec60c9b960c7f3c0c5a320c2d160c09ea0bdf0c0bbd9c0ba5020b8cce0b7ce20b5d8e0b467e0b37520b19740b0ac00ad8760ab5a00a8cf60a864c0a657c0a5f040a522c0a4bcc0a2c620a01a209f5ae09efbe09e3f409bb8809b03809aa9a099f72096920095e8c0949aa093012091bfe09121409035e08f4d608d3a408ca5608bc8408aede089cec088fa6087596086d08086056085c2208476008434608370e082302081f0c080b7208079207fc0a07da3007d2d207cf2807c7de07bd0807b25007a4320799c0078f68076a6a07671e0756d40749fe073a300730d6072794071b6007096207037606faa606f1ee06ef0a06e66e06d57606c79006af1a06ac6c06a718069f2c069c8c0694b6068f88068cf40687d206789e06761c066ea006457e063e72063776062e3e0619e2060ecc05ff8a05fb3c05f91805f4d405ee7805e61205e1e805dfd605d9a605cd7005c36805c16a05bd7405bb7a05b78c05b1b005a61c059ab805933805881e0582a2057f0005799605726e056ee20567d605645605583c0554d2054fb8054e08054aaa0545a40543fa053f020536ce0526b20521f0051ec8051d36050aa605079c05061804fe9204f5a804f42e04ecdc04e71204e2c204de7a04da3a04cda404c98004c6c204c56404bd4204b68e04ae9c04a960049f0a04962404925e048fdc048e9e048c22048ae40484bc047d6e0479d0047638046b94046a68046120045ffa04537c045020044bae04486004462e0445140442e6043e90043b540435fc0434ec042fa404285404232c04201a041a020419000416fe0415fe041102040b16040a1c04025604016003fe7e03fc9603fba203f6e603f32403eaca03dfdc03de1003db6203d7d203d0ca03cfea03ce2c03cab603c3dc03c30203c15003bdf203bb6e03b8ee03b74603b25403b18203a89803a63003a56403a30203a16c039f0e0399940397420395b60394f00392a403911c038ed4038a4a03880a0385ce0380a0037f28037cf603789a0375b80373920372240368fa0362c0035f52035c9a035b40
def trace31_59 : List (ℤ × ℤ) := [(35757, 4361315), (71454, 3974351), (107119, 2448259), (142774, 1863080), (178431, 1430206), (214079, 1384619), (249737, 923996), (285401, 1059200), (321038, 590222), (356715, 1041672), (392367, 1138639), (428023, 427596), (463694, 458512), (499350, 481716), (535017, 521308), (570682, 1103974), (606356, 0), (642023, 623849)]
def qs31_53 : List (ℕ × ℤ) := unpack 356 0xa10be69bc42a8dd12a85d3cc82292e784674727a946ac2da61f4c25e13a05c3ffa58cd24572c045416124ad11e48884a455b14445b9c3fc5243eecea3c85483a4afa38e58a36ec60351514347eec31bf50313b58303b702fbf582d082e2a9bd429db9e297e0828c7ae27c198276d2225db0424f8c42420d823528c230fd0224d6421d064219336206ddc1ef3461e8d5e1e5b641df9541cb4c61c31f01b61ee1b39c21aeac81a779c19e3ea19794c19121018cf08186d1217ef1017b1f2173b4c16ad5c1691c8160bb815f1a815a4e01572d815297814caa2149c741485a81458aa13d62c1382c0135a10130aa412e3e012aade123ccc122af2119034115ee2110f0c10e08210b2f210a3f81077ac102fdc1005ee0fdcd80fcf540fa7520f80180f66600f59a20f0ee80ed2c40ec6f60eaf920e8d080e6b1c0e5ff20e1e540e08fa0de96a0dc02e0d8df60d66d00d37180d11de0cf67a0cdb880cc9d00ca6f00c8d440c7c600c5b200c4ac20c12c80bec000bbeba0bb7500b92c80b8b940b7d4a0b76300b53380b23a20b16520b0fb60b02960ad5980ac9000ac2c00ab6540a79da0a6e140a56d60a3a580a23fe0a18f40a089409f86809d37409c91809b9b409aa820996880987c2096abe09613a095316094e6a09374e0932bc092524090ed2090a6808f49808f04808e37008bdc208b58e08b17a08a95c089d4c08915e0881a8087606086a82084154083daa082b86081d3c080ba608013c07f6ee07e95807d55007ceb807c4ea07bb3407b7fc07ae68079b82078c0a0770d0076dd40767e6075f14075c28075370074dac074acc07451607342807315e07290a06fb3e06f36606eba006e15c06cab406be5c06ad6006a89606a63206a172069a5e069106068c64068a14068332067598066a6e0668380663ce06619c065d3a0656b60649d2063d240634ca062870062254061e4806184206104a060c5606047e06009a05f32205ef5405e9a805e7c605e40605de6e05dc9405d70c05cdea05bbfa05b6ae05b32c05b16c059cc40599600597b0058f500585640583c0057b9a05752605705a056b960566da0558d805543e055130054faa05469a053f2605364e05307a0524f8051b100516dc0514120512b0050fec050e8a0507b004ff8e04fb8804f78804ebae04ea6004e00c04dec404d0dc04cd2004c82e04c47e04c20c04c0d404be6604b99204b5f804b00404aed604a8f404a0d2049b140497a80490e2048fc2048d84048c680486dc048044047f2e047686047574047240047020046f100469ca04659c045c50045026044e26044b28044732043f5e043e66043c7604389a0430fa043008042e24042a640427980424d00422f6041d76041c8c0412a0040ff2040f10040c68040aa40408020401ea03ff5203fd9a03fcbe03fa2e03f87a03f5f003f0e403ee6203ebe603e62003e47e03e20c03dd3203d9fe03d79803d60203cbce03c4de03c10e03be0803bc86
def trace31_53 : List (ℤ × ℤ) := [(36428, 4332984), (72798, 4435275), (109139, 2770997), (145477, 1875120), (181822, 1793996), (218158, 1179587), (254509, 1398520), (290861, 1374333), (327190, 625841), (363553, 669611), (399895, 778244), (436249, 1250268), (472607, 445142), (508952, 485152), (545307, 520223), (581666, 546559), (618028, 1199649), (654385, 644463), (690742, 0), (727099, 707866), (763455, 731854)]
def qs31_47 : List (ℕ × ℤ) := unpack 356 0xb59b08afa6bc9febde96e96492c6f287a1268117d87863e66e760c6a16206806c864233e624cde5ed214545e3251cab64e35ae4d159a47e93246f55e443f2641bc0a4028fa3def523bdbdc3b328838191a3784483663b635d7c632c7dc300c502f33922eca0a2dfc682cd4dc2c759e2ab02c29b10a28bd8c27d4ea2789aa26ae6c26217625dc7a2491ac22e6c22273d6223b7c21cce6205eec1fcb601ee0d01eb3841e5a741dd8961d32081cb9ce1c45641bf9cc1b8b561afd3e1ab8521a328619927819735e18dc3218bece186838182fce17dd10177220173e0a17245816f198165e7416006215d27e1578ee154d38150cf01490d0147cae13ce2e139692133c8a13080e12d4ae12c3cc1291d81240dc12119411e34011d40211a6e4117aaa115da8114f4a10fb0410b73410a9e4108f841068901042521035ba0febbc0fd3a60fb0100f81900f48f00f1cc80ee6fa0ebd000e9e1c0e7fba0e6bc00e446c0e27780e146e0deeee0ddc780d9d580d719e0d3e900d36340d0d020d04e40cf4c40cecc40cc5540c8fac0c80aa0c79360c6a680c37ac0c29780c226c0c14680bd0380bc2f00ba8bc0b889a0b6f640b62f40b507c0b3e3e0b14940b08e40af78a0ae6680acfe00abf380a9e800a93c40a83d20a7e8c0a647e0a5f580a50020a36d80a31de0a19440a14660a05ec09db6e09d22e09cd9409c46c09b6d209a95e0997a8098a88097d8e094f1e094afc09368609266a0912940906d608fb3808ebe608d54e08cde008c2d208b7de08b43e08a9700894220882b00863fa08609e0859ee084ffa084cae0842da083c5a08391e0832ac081f94081c6e08130a07df6807d69007cdca07c23807a8aa079ac0078798078230077f80077a2407722a0767a0076266075fcc0758080748b2073c1a07399c0734a2073228072d380725de07175407090806ff9e06f1ae06eacc06e63c06df7006d67406d20006c92806c4c406b59206b14806aae206a8c406a48a069e3c069c240695e8068b9a067762067168066d74066b7a06542e06505c064e760645020639d20637f8062ec806278206221a061cba06176406079806026605fef405fd3e05f30605ea9c05e0a405da1205cd1805c1ec05bd2e05ba0a05b87a05b55a05b3cc05ac1205a2e8059e5e0599da058c7e058b04057f5e057dee056e40056a0805647405604c055d8a055c2a05596e0553fa054fec0549360547e205414005381405319a052dbe05261a0524d605225005210c051acc05135e05122405086205072c05038e05012804fff604fa0404f54e04ead204dd1a04dad804d77a04d30404ca2e04c91604c6e604c28e04b9f404b8e204b6c204b28604af6004ac3c04aa2604a3f204a2ea0497ba0494b60493b40490b6048eb8048bc00484e20481f6048006047f0e047c2a047a3e0477600471b0046edc046c0e04658c0463b40460f2045b7a0457dc04552a0453600447de04400c043bbe0438540436a2
def trace31_47 : List (ℤ × ℤ) := [(37202, 4122833), (74350, 4945728), (111482, 3155317), (148610, 2435654), (185748, 1859267), (222879, 1645607), (260024, 1219242), (297174, 1100866), (334298, 1583362), (371454, 721059), (408598, 771509), (445741, 440271), (482895, 921386), (520040, 1488495), (557182, 0), (594339, 559001), (631500, 1229201), (668644, 0), (705789, 1382280), (742941, 742574), (780089, 0), (817238, 815625), (854398, 843274)]
def qs31_43 : List (ℕ × ℤ) := unpack 356 0xbffdb0aecc3aa4f332a06e4a943f068d1a108396de78bc9073f47671b4126d73ea6b71ca67a4225c375459667e557c2a54414a4e99ae4d8f2c4a986047d9704620e043b23c416d5640b4423d51043cae5a3b72f03ad9fc3781263484883397a033244632438431007a3098602ea8be2d91e02c87bc2b89782b37362a479429ad8029621a27f8862625e625a84a256ab024f1d22361cc22c08821c024218ea2212d4a209f561fe94a1f65e21ee6a21e94041e1b461d7ff61d34a21ca2641bf3701bd1721b2c381b0c161aad741a6fca1a155a19a076196788194b721913fa187324180c5217da2c17784617487e17023c167a9216649015a5d415690a1506a414cd4614951e1482aa144c1013f38c13bfde138d3a137c92134b42131aea12fb3412eb80128f641245441236b81219e411ef5011c58411b7c01166e0114c8c1125a610f2d410b4ee1084ac1049dc101bfa0ffa380fd9020fc32a0f982e0f788a0f63b80f3abc0f26900ee1900eb1c40e79f80e70d40e43cc0e3aee0e294e0e20900df5740dbace0daa660da2400d92140d5a9e0d4b180d43640d34140ce98c0cdb080cbe620c9b440c7fb60c721c0c5dec0c49fe0c1c720c0fac0bfcb60be9fa0bd15c0bbf260b9b620b8fa60b7e3a0b78760b5bfa0b565a0b45960b2a140b24a40b09c20b04700af49c0ac62a0abc0e0ab7060aad060a9e280a8f740a7c160a6dc00a5f900a2cce0a28480a11ec0a005009eaa209ddce09d11a09c05c09a7aa099f8a09937409877c0983860977b609606c094d5a092bca09281e0920d00915ee09125409079609007a08fcf008f5e608e10808dd9608d354089ae20891380887a2087afc085f0c084fd6083ae808350008320e082c3408237a0817f6081240080f680806ec07f62807e86407e5aa07e03a07dd8407d82007d01607c03407b09007a64807970c078f86078a8a07831c07794a07746c076ac00765f407555a0750a80749aa0747580742ba073bd607398e0732bc07277a07115e070ad807068407045c06eae606e6b806e4a406da5006ce1606cc1006c20606ba1206b42806ae4806a87206972e069182068dbe068bde0680b4067782066c9c06656c06573e064b080645da06426a0640b4063d4c063b9806332606292206242a061f3c0610a0060f0606024a0600b605ef9405eaf805e4de05e05405dd5005dbd005d8d205d2dc05ce6e05c71805c5a205be6405b45c05ad4805a91205a0b6059f54059c92059b3205945c058c3e058ae405803c057ee8057af6057856057708057088056b60055fea0550ee054e76054ac80545e6053c3e053b0c0538a80533e8052a82052958052704052264051ef0051b8205193c0512740511540505180501cc0500b404fd6e04fb4204f80204f08004ed4e04eb3004ea2204e6f804e4e004e1bc04db8404d86e04d55c04ce4004cc3c04c93a04c33e04bf4a04bc5804ba6204b39504add004a54204a090049cd4049af8
def trace31_43 : List (ℤ × ℤ) := [(38070, 3998107), (76096, 5482823), (114116, 3332404), (152131, 2763821), (190153, 1870136), (228180, 1658407), (266215, 1704801), (304251, 1142341), (342264, 1615363), (380314, 1096979), (418341, 806926), (456378, 863389), (494415, 492713), (532442, 1031128), (570478, 1091796), (608521, 573982), (646565, 625596), (684598, 670817), (722627, 704777), (760664, 0), (798702, 1546915), (836732, 831018), (874775, 0), (912810, 912767)]
def qs31_41 : List (ℕ × ℤ) := unpack 358 0xb75310acff10a841b89b7a4c93fc1c8a02207ea04e799c7c773ffa72cabe70af886cb26260b6e85dc2e859a7b0585d72526f3a5157b84e3be84b5aae498ca046ff9c449e6043dc46404eba3fa4203e59523db8e83a364837145c361be635a2ec34b73233646832f73830ef6a2fcaf22eb3d22da9262d52e22c578e2bb5f82b66e229ebac280248277e8c273df226bf2e251ba424728223659e2331b022cb982236b82177cc20edfa2068842011de1f933e1ef05a1ea1581e07f81d507c1d2cd61c7f8c1c5dd81bfa981bb9ec1b5b121ae07c1aa4c81a87521a4d2619a4781938a2190408189d5c186b40182190179348177c3216b42a167468160d3415d10c1596261582cc15498814ecb214b67e148162146fea143c3214097e13e83e13d7c613772c13296e131a2c12fbf012cf4812a37012950012402e12249411fbc611c67a1185901152f211154410e52410c1be109eea108800105aec1039bc1023e80ff8ec0fe3c20f9b660f69440f2ec00f252a0ef5f00eeca20eda260ed0fa0ea3c40e66420e550e0e4c820e3b8c0e01620df11a0de9040dd8f60d8aca0d7b920d5d860d38b00d1bca0d0d880cf85c0ce3740cb3ae0ca64a0c92660c7ec20c64f00c51d60c2c540c20060c0dc00c07b40be9d60be3ee0bd25a0bb5800bafcc0b939a0b8e060b7d6c0b4cb60b421c0b3cd40b32580b22c00b13540aff060aeffa0ae11a0aabde0aa7200a8fae0a7d340a66780a59040a4bb00a3a220a203c0a17b60a0b0a09fe7c09fa5409edf009d58409c184099e50099a780992cc09876409839c0978580970e4096d2e0965cc094fe8094c4c09418a09065808fc3408f22608e4e208c79608b7a208a1ae089b7c08986808924208891c087d0808770a08740e086b28085994084b24084848084294083fbc083a140831a60820fe0810980805ce07f5d607edf007e8b607e0ec07d6a007d18407c76007c25607b0ee07ac0207a4ac07a23e079d6607962c0793c6078ca00780d00769a20762c8075e40075bfc074148073ce6073ab8072fe40723100720f207166a070e120707de0701b606fb9806e97c06e38806df9606dd9e06d1e806c84406bcd606b54c06a66c06999e069430069096068eca068b3606896e0680920676100670dc066bb0065c5e065aae064d54064bac0639b40634de062e7a0629b606268c0624fa0621d6061b960616f00613db060f3e060db806061e05fb9a05f42c05efc205e6fe05e58a05e2a605e13405da0805d18405d01c05c4ec05c38a05bf6605bca605bb4605b47605af0e05a3080593500590ba058cde0587c0057d9e057c5e0579dc0574e0056b040569cc05675c0563b9056282055ee4055b4a0558e80551ca05509c0543c8054052053f2c053bbe05397605360e052e2e052ad605289c0527800524300521fc051eb405182e0514f00511b8050a440508260504fe04feb804fa9204f77c04f56e04ee4d04e83e04df4604da5804d76904d66e04d47c
def trace31_41 : List (ℤ × ℤ) := [(39007, 3816022), (77982, 5811466), (116953, 3583879), (155923, 2811573), (194902, 2248841), (233887, 1943565), (272883, 1787510), (311868, 1198358), (350838, 1324363), (389842, 1106836), (428821, 798082), (467811, 1324391), (506797, 471293), (545775, 529684), (584768, 1689630), (623765, 1209701), (662750, 0), (701737, 672535), (740719, 721150), (779714, 757677), (818696, 0), (857674, 1662990), (896667, 893378)]
def qs31_37 : List (ℕ × ℤ) := unpack 362 0xbfb2daba7256ac493ea3fbb298ed9a8c50c486c22a84244c7f33b07cde307872a46b2b8c67e5d26358f461eb025b58a85a22ee56b1165380285180284eac8c4c09724b325a47427c4685704516e044651e4081563d08ba3bf5663b6f583a6a2238f2b83879bc3639ba34f5a433c0583298d632393e3122c0306fb23018102e73da2c558e2bc3942b7bfe2aef86291ea028633627394026ffb4268e9425e99c25160a247d5223e97023896c22fd1a22489c21f11021471a207bc82054481f94401f6eea1f00ee1eb9441e502a1dc8521d862a1d65841d250e1c6a241bf2a61bb85c1b46981b0f101abd681a1fbe1a062a19288218e1dc186f80182cd617eb9217d6201796ac172fcc16f3bc16b8e216a586166c38163408160f3015fcf01591e4153bbe152ad615095614d7da14a746149746143948141ab213ed7c13b26c136a7c13326812ee0e12b8ba12917e126ae6125184121f9011faca11e29811b2f6119b84114b561113c810d2f010c8501093fc1089ac107532106b081038f00ff4c60fe1b60fd83e0fc5700f84fe0f72f40f69fe0f58320f01940ef0b60ecf6a0ea69a0e86940e76c60e5f500e48260e13380e04600dee560dd8920dbbf40da6cc0d7d3c0d6f980d5b580d54a60d338c0d2d000d19860cf98e0cf33c0cd3fc0ccdd00cbb6a0c85700c79b00c73d80c68380c56f00c45da0c2f580c1eae0c0e320bd3340bcdf40bb3f80b9f800b864e0b77640b68a00b552c0b387a0b2f080b20fc0b13140b0e780b00be0ae5ae0acf860aa8840aa43e0a9bc00a8f1c0a8aec0a7e700a762e0a72120a69e20a51a20a4da20a41b40a001c09f4e009e9bc09db0809ba9209a8e60990900989b4098648097f7a0975580967f4096150095e020954260940aa0930ac092d8009272e092408091dc409146c0901f608efcc08e3d608d22408c96408c39a08baf608af8e08a9e4089ea80899140885c808805608783408758408702408682208657c085d8e0850780836c8082f32082a2a0827aa080a120805380802cc07f6cc07e89607e63c07da9007d15407ca7407c3a007bcd807b85b07a8c807a22e079dce079ba0078ea60783f807774e076ef4075e78075046074a42074646074448074052073e580734860728e207231e071d62071027070c68070a8a06fbbe06f9e806e5fe06e0a406d98e06d44606d0c606cf0606cb8c06c4a006bf7806bc0f06b6f206b54006acd406a12e0698f406940e068a580688bc0685880683ee067bfc06728c0670fc06649806630e065e78065b6c0659e606525a064c5c064375063f0a062d9e062ac00626780620cc06159406143006116a060be40600f805ff9c05fcea05f8e105f78805f38605ef8a05ece405e50205e3b405d57c05d1a805d06205cc9405ca0e05c64805bd8e05b9d805b76205b62605b27a05b00a05ac6605a52c05a19605a065059e040595c0059368058fe80588f605845e0580f0057eaa0576c305712b05700e05661c0560a6055d67055c50055a28
def trace31_37 : List (ℤ × ℤ) := [(40079, 3169387), (80136, 6701414), (120197, 4255197), (160257, 2949136), (200326, 2509242), (240398, 1514889), (280475, 2030498), (320544, 1764285), (360602, 1721764), (400686, 1151501), (440751, 1260615), (480819, 908968), (520890, 1508399), (560955, 536773), (601029, 0), (641108, 1865807), (681176, 1336806), (721243, 702789), (761309, 0), (801389, 765959), (841452, 821331), (881520, 862916), (921592, 0), (961664, 1894002)]
def qs31_31 : List (ℕ × ℤ) := unpack 366 0xc3b8ccb686f2a7792ca0d73a9db7b697d2569509308fc2a27fe9a67c01c876937674deb06d06b86b950c67788663a97c6146625de6b65ac0f259c03a550d4a542ba852762451a1fa4cfd7848d8de47904046f04045b87c43f86843680240b8843f35b43dc48a3c63d83bf1be3aa55839cfa239670a37718234ea3e343c0433e692333eea31140a3034582ed0b82e8c0a2e05022d401e2c439a2b8d522adcd02a6a3829c2bc28eb4e2882d027b7f626c54a26962425b0f225846225011c24ab94242e22238bfe233d0823161022c92221ea0a215b6a2115da208e10204bca1fea541f2e241f0f9e1e070e1db2bc1d2a3e1cdaac1c8cc81c732e1c27721bacaa1b64fa1b1ebc1b07a01ac33a1a802c1a54301a3e6819bea41957d41943a6191ba818e09a18a69e18938618235617fed417c8de178260172c8416e99416980016585a16298615fb7615dd2a15a18c1575a81558c6151fee1503f214a43c1461f014148a1407dc13c96613bd1813a4a6139886135cba130b6012f49e12e95212d2e21285f412706c1265bc12507e11e91c11d4fa11ad3e117c8811564e114372112770110bca10cc9e10bae610a09810869e106476104b3610199a1009540ff1280fe9280fc1a60fb9d80fa2980f7c700f74e40f4f9a0f483a0f32440ef1d80ee3d20edcd80ecef80eba5a0ea5f40e8b180e77340e63860e1d1e0e16d80df7d60ddf680dc1560daf880d9dea0d86b20d64700d592c0d48680d37ce0d324e0d21ec0d019e0ce72c0cb89c0cb3840ca9620c9a4c0c954c0c86640c7c8a0c77a20c6ddc0c50ea0c4c240c3de80bef9e0be2340bd4e80bc35e0b9c9e0b87860b6a7c0b624a0b5e360b56160b49fc0b3a020b32160b2e240b22600b0b1e0af8080af43e0aecb40ae8f20ae1760ad6500ac0480ab5650aaa980a9c520a87320a7cc20a75d80a6b8a0a5dec0a572a0a49c00a43180a35e30a2c100a25900a1bdc0a18a40a123c0a08ae0a058209fc0c09ec7009cdc609c4b809beb809bbba09986809929e098fba098168097070096da2095fb409576f0954ae094c7a094454093c3c0936e109244a091c6a09173209149809051a08f85a08e93c08df4408cb9808baa808b37808aeb608ac5608a79a08a540089988088ba20884c0087dea086e1f0869a608676a0855c20853920848b3083bcc083568082cf40826a6082278082062081c3c0813f8080dd20809bf0803a60801a007f79207e9aa07dfd807da0007ce6807cc7e07c8aa07c6c207bd4607b20207b02607a15a079f86079a0a079668079498078b9407846e0779cf077488077109075fbe075c5207573607507007430c074164073e1407377c073293072a720728d407259a0720cb071f30071a680715a607127c07091407078406f68c06f1fa06f07606ebea06e8e606e46606d9fc06d58e06d29e06d12606ccc406c9dc06c58206bce206b89a06b72f06b45606aa7a06a7ae06a382069b360695ba0691a4068eec068d9306857d067ed1067d7c06719e066b1a0667390665ec066358
def trace31_31 : List (ℤ × ℤ) := [(41406, 2042477), (82807, 7643530), (124205, 4837752), (165608, 3683891), (207015, 3146691), (248424, 2488968), (289836, 1868471), (331238, 2169449), (372635, 2133977), (414050, 775493), (455454, 1725116), (496857, 1420222), (538263, 1554792), (579661, 1121084), (621073, 1218586), (662481, 1303841), (703886, 0), (745290, 744048), (786692, 1557130), (828103, 816293), (869505, 1699235), (910906, 0), (952315, 944693), (993719, 0), (1035126, 1012979)]
def qs31_29 : List (ℕ × ℤ) := unpack 376 0xc31d7eb305f2abeee6a8983ea24ac69f507299acc088bbf8848f267ec0f07cee0c748b9a73006e6e9b506a890867fbca64608e6103385ff0cc5aeae459f9b4582602574338524cbe4ddf004c7fb84bd4ae4a876a48a870480e14452f2c4391ae42070e408e0a4014123eb0c03dcc4c3d5c7e3b445e38907837d63a377ae436c7ac347686338768320b4031c1d631317e305f042f51162e8e3e2dd1902d57102ca4082bbdbe2b4e0c2a75342971cc293f64284a64281ac0278e6e27330026ace625ff9425ab2c258184252f482440cc23a858235dfa22ccd22285fa221dcc2154a22134022019321fbf101f2d281ed8181e84d61e69781e18821d95421d48a21cfd8a1ce4d81c9bba1c540c1c25081c0dc01b852c1b17421b01b01ad6f21a97d01a59d41a456c19cd8019a67a196cca19216e18c5a8187e1a1826e617e2dc17b0ce177f90175f2e171f7216f08616d1a81694e41676fa1610ac15c9cc15770e1569821526be15199414ff7414f27c14b292145b9c144348143734141f3813ccfc13b5f813aa8c1393d6132554130fce12e55412b14212886612743c12564c1238be11f53611e24611c62811aa621185e0116ae01135da112474110a9c11021010d7d610cf7c10b6a2108dd81085c8105dea105608103e900ff9b20feab40fe3400fd46a0fbe600fa8920f8bdc0f76980f618e0f23c50f164c0f0f980eee720ed4540eb42e0ea1280e8e520e75800e50e20e44d60e32ea0e212c0e1b4a0e09c60de7400dcafa0da9a50d99340d93c40d88ee0d78cc0d73740d63860d58fc0d53be0d494c0d2a5c0d25400d160a0d06f70cc25a0cb4020ca5cc0c930c0c69a00c53120c34080c2b460c26ea0c1e3c0c114c0c00380bf7c00bf3880beb230be6f40bce180bb9b00bb5a40bad940ba9900ba1900b95a40b7e180b72750b66e80b57a80b41140b35ea0b2e860b23820b14f20b0dba0aff640af8460aea290adfa80ad8b40ace560acae60ac40c0ab9d40ab6720aac540a9ba40a91b90a7adc0a712e0a6ac40a67920a41d00a3ba00a388a0a293a0a17180a14180a053409fc5b09f96a09f0a609e7f009df4a09d98f09c5b009bd4409b7b009b4e809a45a0996b8098690097e91097be80966e00954c4094d18094800094576094068093de209315c092ee1092282091b260913d60902f508fe2c08fbca08e8ea08e69208daf508cd2a08c65608bd4a08b68e08b21608afdc08ab6c08a298089c040897a7089124088efa08843c08755e086ade08649e085c5908583c08562e08521608500c0845ea0839e00837e208281208261c082040081c5e081a6e0810ca08092607fdcb07f82807f46b07e3c507e1ee07de4607d8d007d19207c34207c17c07bdf207b6e607b1a707ac6f07a8f607a73c07a3c8079ea3079cec0797d00792ba078f5a07854a0783a007717c076c98076afa07661e0762e6075e160752f2074e36074b120749800744d20741b6073d100733d6072f42072dbf072ab607202a071d2e0718b607173b070fd80709fc07059c0702b607014306f8a106f17d06f01206e36206dc6c06d84506d6e206d422
def trace31_29 : List (ℤ × ℤ) := [(42880, 1343358), (85767, 7877007), (128649, 5446454), (171530, 4169178), (214418, 3093698), (257303, 2799560), (300190, 2505763), (343072, 1617145), (385948, 1776525), (428840, 2409228), (471725, 908936), (514602, 1956477), (557489, 1615505), (600369, 1163981), (643253, 1241204), (686140, 1349148), (729025, 710579), (771906, 732962), (814790, 0), (857675, 1677767), (900556, 869965), (943437, 1825381), (986326, 959646), (1029208, 0), (1072095, 1045906)]
def qs31_23 : List (ℕ × ℤ) := unpack 383 0xc1c38eac6772a723cc9fd1e29d853092f2ce91008a8b75ec8653bc831c147e90027a51fa78f7f672a29a71727e6f24cc6e06d867c4f0622f6e6074845f9cdc5df8a85b9cba5ada18573b7a55321e53408e51652e50cb664f0b624deb564d5e5e4aba604751fc46672845f3fe45120642262440f8a43f19503ebcc03e06c23cfd603ba9063ab35839c572392afc3849423726e4369a0e3588a634419034020432cd1a32910a31e01c316cd230c3be2fe9362f7eca2f4a442ee2922db5e22cf5a62c97e22be0de2b878a2b042e2a068a29dd662878d028072a274f3226e3f4267af826587625f262254ce424ec46248d98246e7424124423b7e2237c9a235f4022b30a222876220d4421d75e2187c421399e211fe02088ae205778200ebc1fafb81f3c021ee1c81e73d41e1e0a1ddeee1da0d81d78021d27a61cec7e1cc5921c78f21c533a1bd23c1b78e01b108e1aff781aab481a9ab01a79c01a69661a18d019ab28198c7e197d42195f0418f75618da5018cbe818af46185aef1823ee1808cc17d33c179196175e121744a4171ee616f9a216a47c168c9a16692816462216181a15f61015b334159d44157cb01571e8153caa1532221512cc14df6014d53414a2f0149900147b681467dd1424941411ac14084413f59213d9c613be48139a14137f461364be1316d71305da12fd6812d39a12b2ae128a26127228126a37125a68123b1c120cf011fdc011e72811d0c811c95e11b348118ef31187c011641a113a1311255a111e7c1110d210fc7c10f5c010e1aa10d46010cdc410c098109994109326107ff6106cf310167010106710045e0ff2720fdacc0fa6920f8a240f63000f57f60f52760f47840f37340f21aa0f16fe0f11ac0f07150f01ce0ee2780ec8bc0ec3a20eb9780eb4680eaa520e9b4a0e7d980e6eed0e605e0e4d220e3ed90e30aa0e22980e19460e0b620df9060defea0dddd60dd4de0dc3110db5d40dad100d9ffc0d9ba60d93040d86220d81dc0d751c0d60100d53910d36bc0d2a880d22720d1e6a0ceece0ce7000ce31e0ccfd00ccbfb0cb8f00cb52a0ca2640c973b0c93860c88780c7d7c0c72940c6b5b0c60930c524e0c47b00c40a60c3d240c28440c17160c02b60bf8a10bf5460bdac20bc3ee0bba400bb3d40bb0a20baa400ba7120b97480b94250b848c0b7b460b720e0b5cc50b56be0b53be0b44d10b3bee0b38fc0b2a570b18f40b10560b04ee0afc700af6ce0af4000aee660ae3440adafa0ad57b0acd440aca8a0abcfe0aaa3e0aa24b0a9d020a95220a8ab30a85820a82ec0a7dc40a7b320a6e6a0a5f3c0a5cb80a57b50a48c80a46500a3eee0a3a060a37960a2b700a21cc0a13790a0c5e0a07a909f2a909f05809ebbc09e4da09dbba09c9ac09c77009c2f809ba1809b37909ace309a88409a65609a1fe099b810999580992e4098e9f098c7a09883a097b8a097970096292095c68095a5c09543c09502c094a1a093c10093618093222093028092a400926540920780918b50914d8090f12090d2909095408fc0a08f84408f2a408f0c508e77608e01208da8e08d6e608d51308ca2f08c12f08bf6408af6608a69e08a161089fa4089c2a
def trace31_23 : List (ℤ × ℤ) := [(44831, 0), (89668, 7999332), (134498, 6197754), (179331, 4784786), (224165, 4575164), (268999, 3472662), (313832, 2897252), (358665, 3017478), (403493, 2308158), (448328, 1732015), (493164, 2341790), (537992, 2085008), (582828, 1672321), (627660, 1239469), (672495, 1278198), (717326, 2072694), (762158, 1487538), (806992, 781550), (851827, 1636124), (896660, 1778414), (941493, 936670), (986321, 966173), (1031157, 0), (1075991, 0), (1120825, 1085876)]
def qs31_19 : List (ℕ × ℤ) := unpack 400 0xc17754beaeb4b1e28caf8764a8d21ea29b449eb634993510941264926f888ac4d68954b4868adc8530b47d9d8e76db1a74c2f073bde271c1386ee6246dfa8a6998d86721ba64c7686287f461cdcc5faf765e52c65da8205a75d45655c655398054ae18539c8e50133a4ea6404c62044bf1f64b15a649d466483866470f0045ef0445340a4422c842c34a4218ce40cdd63f41e63ef4f83d7f063d364e3c60223bd4943b07e639ff5c397e88393ef438c16e37556e366cbc35fb3c351dae34b18c34128a32df8032adb230fe0a3074782f95c42f13f02e94da2e6b162def842d27302cb23a2c3f9e2c19ec2baa522b3cea2af5262ad19e2a012829596629387a28f73c2896e028384628191e27bcc727621627268426ce78265b7425cf60256228252c7924dd0e2475362428d023dda823ac3a234af223035422d4382277762249ce21ada821417a20c33220ae8420489c203486200ca61ff8da1f974c1f25431f12901eed701edb001eb6641e38e01e15c01e044e1de1a61d7b8b1d38f81d18201cd74a1c87d01c49741c2aac1c1b611bfcfc1bcfe01b68cc1b4be41b20fa1af6961accb71abedc1a95a81a44b81a2a2a1a02ba19f5ae19b53819a87c19828c19444c1937fc18fb2418ef1a18cb4818b39f1884d318622c184b4a183fe81829441807a017e65817ba86179a101779f4171ba517071616fcdc16ca4216a26616715616544c164aaf16378c1611a815d9c415c76215be3d15ac081590f21587fa156d3c15414115388a150d6414da8314c16c14b91c14a892148ff41487ce146f7c145f6814576614477614183a14107213f93813e23513882f13797c13722b13639a134de813314812f21012e43d12cfa412a0441292e6128c3e127efe126b3e12512e124440123dd01230ff122a9c1204ac11e58611df5811d30a11cce811c0b411ae82118a901178cd11672e114fe6113e9b113325112d6e111c6611111e11004e10ea1410df0e10c92c10be5010a8c51098be108e20107e4e10790e106e98105f021059d6104a66103b151030ec1021cb0ffee40ff01e0fe6540fe1740fc93d0fa7d20f9e600f99aa0f824c0f7da90f669e0f620a0f4b500f3dcf0f39520f2bf00f1ea40f11700f08b10efba30eea5e0edd840ed5000ed0c20eb77c0ea2ae0e964f0e8a040e7dcf0e79c20e59a80e3e040e324c0e2a880e26a80e1ef00e1b160e07fa0e042d0df14c0de6120de2590ddae80dc1250db9d80db6360da4270d99640d95d40d84190d6f0c0d649e0d56d00d4c880d45b80d42500d3b8a0d2e100d24060d1d5f0d136e0d10200cffba0cf2b90ce9080cdf690cd9040ccf7a0cc2d90cbc900cb9700cb3300cb0140ca09a0c8e3a0c8b300c851f0c730e0c70100c67200c61300c5e3c0c4f860c43dc0c32870c29ec0c24390c0acd0c08000c026a0bfa140bef0a0be1590bd9300bd67a0bd1120bc6520bbe4f0bb6570bb10c0bae680ba9260ba14b0b9eae0b96e00b91b30b8f1c0b89f40b7a9a0b78100b68e50b5c600b54ea0b52700b4b060b461c0b3ec20b302f0b2dc20b268a0b21be0b1f5a0b18320b13740b0c5c0b02f70afe480af74c0af4fb0af0580ae0420adbb20ad4e20ad29f0ac7580ac51b0abe660ab7ba0ab34c0ab1170aa3e70a99030a96d80a92850a837c0a78da0a72830a70680a6c34
def trace31_19 : List (ℤ × ℤ) := [(47322, 0), (94649, 5904601), (141971, 6668260), (189294, 5680280), (236618, 4364456), (283942, 5151908), (331266, 3079707), (378590, 3890317), (425910, 2815727), (473235, 2674452), (520561, 2484053), (567882, 2213123), (615208, 2367638), (662530, 1931250), (709854, 2751360), (757178, 743072), (804501, 1583756), (851826, 1633255), (899149, 1742144), (946475, 1845140), (993797, 961893), (1041118, 2036986), (1088443, 1052269), (1135768, 1127973), (1183093, 1144440)]
def qs32_89 : List (ℕ × ℤ) := unpack 3 0x43d0004120003fdc
def trace32_89 : List (ℤ × ℤ) := [(32210, 3089)]
def qs32_83 : List (ℕ × ℤ) := unpack 9 0x4f400048b60045d600447a0041ec0040b6003e6a00378a0035d8
def trace32_83 : List (ℤ × ℤ) := [(32635, 9365)]
def qs32_79 : List (ℕ × ℤ) := unpack 14 0x5948005344004c6600495e0047f20045420043fc004194003a5a0038920036160035500031bc003114
def trace32_79 : List (ℤ × ℤ) := [(33081, 14632)]
def qs32_73 : List (ℕ × ℤ) := unpack 22 0x65840060a0005a1c0052ac004f66004ddc004af20049920046f8003f26003d38003a8a0039b20035d200351c003314003132003006002e5a002ccc002c4e0029fc
def trace32_73 : List (ℤ × ℤ) := [(33564, 22872)]
def qs32_71 : List (ℕ × ℤ) := unpack 26 0x70f4006860006358005ca60055020051a400500e004d10004ba60048f80040ec003ef0003c30003b5200375600369a003484003296003160002fa8002e10002d8e002b2c002ab80029da00296e
def trace32_71 : List (ℤ × ℤ) := [(34061, 27678)]
def qs32_67 : List (ℕ × ℤ) := unpack 34 0x7b120077b2006e9a00694600622e005a140056840054d60051aa00502a004d540044cc0042b4003fc8003edc003aa40039de0037a800359a0034520032820030d0003046002dbe002d46002c5a002be800296800272e00267e00262800258000248e002440
def trace32_67 : List (ℤ × ℤ) := [(34585, 36155)]
def qs32_61 : List (ℕ × ℤ) := unpack 48 0x8f3e00872c00837800797c0073a2006bd60062f0005f06005d2e0059b200580c0054ee004b9200494200460e00450c004068003f8e003d20003ae000397800377a00359e00350600323e0031ba0030b800303a002d7c002b08002a460029e80029300028280027d200263c00255800247e0023ac00236a0022a40022260021e80020c0001f42001edc001ea8001e46
def trace32_61 : List (ℤ × ℤ) := [(35161, 50225)]
def qs32_59 : List (ℕ × ℤ) := unpack 55 0xa2aa00941a008bc20087ee007d9a00778c006f7e00664c00623e006056005cbc005b080057d0004e22004bbe00486e0047620042980041b6003f34003ce0003b6a00395a00376e0036d20033f200336a00325e0031dc002f06002c7e002bb6002b54002a9600298400292c00278800269c0025ba0024e200249c0023d20023500023100021dc002052001fe8001fb2001f4c001dfa001d70001c98001c6e001c1c001ba2
def trace32_59 : List (ℤ × ℤ) := [(35757, 58564)]
def qs32_53 : List (ℕ × ℤ) := unpack 66 0xbb3800b51600a4de009b94009750008bd2008516007c1c0071e0006d5e006b3e00673c0065560061c00056fa0054520050a0004f78004a2200492600465a0043c4004224003fd8003db6003d060039d400393c00381200378200345a0031880030a800303c002f68002e38002dd4002c02002afa002a000029100028c20027e000274e0027080025b20023fa00238400234a0022d800215e0020c6001fd4001fa6001f4a001ec4001e18001d9c001d24001cd6001c64001bd2001b8c001b02001a5c001a3c
def trace32_53 : List (ℤ × ℤ) := [(36428, 74698)]
def qs32_47 : List (ℕ × ℤ) := unpack 67 0xeb0600d32000cc3400b9ea00af7000aaa2009dac009612008bf400806a007b540078ee00746a007246006e3a006214005f16005aec00599c00539800527e004f56004c6a004a960048000045960044d000413600408a003f3a003e98003b080037da0036de00366400357600341e0033ae0031a0003076002f5c002e4e002df6002cf8002c54002c04002a8200289200280c0027cc00274a0025a20024f60023e40023b00023480022b20021f00021640020dc002084002004001f60001f10001e74001dba001d96
def trace32_47 : List (ℤ × ℤ) := [(37202, 90521)]
def qs32_43 : List (ℕ × ℤ) := unpack 68 0x121ae0100e400e6c400df3200cb3600bfc200ba8200ac5800a4080098fa008c5c0086cc00842e007f3e007ce800787c006b340067ee0063600061f2005b60005a2a0056b8005386005186004eb2004c10004b3800474800468a00451c00446a004086003d0e003bfa003b74003a6e0038f600387e00363e0034fa0033c400329c00323c00312600307200301c002e76002c58002bc6002b7e002af200292200286600273c0027020026900025ec0025180024800023ec00238c00230000224a0021f400214800207e002056
def trace32_43 : List (ℤ × ℤ) := [(38070, 106994)]
def qs32_41 : List (ℕ × ℤ) := unpack 69 0x14c14012fd0010d6c00f20400ea1600d51e00c91e00c39a00b4c000ac0a00a070009334008d60008aa2008572008300007e5c00706e006d0000683a0066ba005fd4005e90005af200579a00558000528a004fc4004ee4004ac20049fc00487a0047c00043ac004008003ee6003e5a003d48003bbe003b400038e200378e00364a0035140034b000338c0032d00032740030bc002e82002dea002d9e002d0a002b22002a5e0029260028ea0028720027c60026e80026480025ac0025480024b40023f600239c0022e80022140021ea
def trace32_41 : List (ℤ × ℤ) := [(39007, 121741)]
def qs32_37 : List (ℕ × ℤ) := unpack 70 0x181ec016ffa0150a8012a8c010c3001036400ec2a00dedc00d8c000c84a00bea200b1c800a31e009caa00999e0093e000912a008c06007c960078c800737e0071d4006a300068c80064c8006112005ebe005b7600586400576a0052d60051fc005050004f82004afc0046f40045b40045180043e80042340041a6003f0a003d90003c28003ad2003a6200391e00384e0037e800360000338a0032e000328c0031ea002fcc002ef2002d98002d56002cd2002c12002b1c002a6a0029be0029500028ac0027da0027740026ae0025c2002594
def trace32_37 : List (ℤ × ℤ) := [(40079, 146679)]
def qs32_31 : List (ℕ × ℤ) := unpack 71 0x1fe6c01cc9e01b7320191d20164540140180135980119de0109fe0102b400ef0e00e38800d43200c2b200bafc00b75a00b08000ad4200a7200094b400902a0089d80087de007ebe007d1000784a0073dc007116006d2a0069800068560062e00061da005fdc005ee60059800054b000533200527800510c004f04004e5c004b3c00497c0047ce0046340045b000442c0043340042ba004074003d84003cb8003c56003b9200390e00380a00366c00361c00358000349a0033740032a00031d400314e00308c002f92002f18002e2c002d12002cda
def trace32_31 : List (ℤ × ℤ) := [(41406, 191784)]
def qs32_29 : List (ℕ × ℤ) := unpack 72 0x28b3a02219e01ec6401d57c01ad88017ce801562a014af2012d50011c5601148c00ff8a00f33a00e2d400d01e00c7e000c40000bcac00b93600b2a6009ef6009a1a00935a00913c00877c0085b2008096007bda0078e20074b00070c8006f880069b200689800667a006572005fac005a860058ee0058280056a40054780053c400506e004e8c004cc2004b0c004a7e0048e00047d60047540044e60041c20040e800407e003fae003cfc003be6003a2c0039d800393000383a00370200361e0035440034b40033e40032d800325800315c00302e002ff2
def trace32_29 : List (ℤ × ℤ) := [(42880, 226206)]
def qs32_23 : List (ℕ × ℤ) := unpack 73 0x36dbc03351c02aff4026cd6024ff6021d9401e04601af6e01a148017bea016682015cb00142340132ae011e0001066a00fc0600f72000ede400e98600e14200c86c00c24e00b9cc00b72000aad400a89200a220009c2800986c009322008e34008ca00085440083e2008134007fe80078a2007224007022006f26006d3e006a8000699e00656800630a0060c8005ea0005dec005be4005a940059f00056e00052e80051d800515200504c004ce6004b8800495a0048ee00481a0046e600455a00443e00432800427400416e00401c003f7a003e3c003cc0003c76
def trace32_23 : List (ℤ × ℤ) := [(44831, 317434)]
def qs32_19 : List (ℕ × ℤ) := unpack 74 0x53bb604268603e1fa0340ca02ef8a02cc96028f9a024562020a4201f92201cbe601b1fc01a61801860a01733e015a36013da8013114012b28011ff8011ab00110ae00f29e00eb3600e0ea00ddac00cecc00cc0e00c44200bd0a00b88200b21c00ac2400aa3c00a152009fa6009c68009ad6009208008a2c0087bc00868e00843e0080ec007fda007ac20077e400752800728c0071b2006f3c006da6006ce000692a00645e006314006270006132005d16005b6e0058cc00584a00574a0055d40053f400529c00514c005072004f36004d9c004cd6004b5600498a004930
def trace32_19 : List (ℤ × ℤ) := [(47322, 436535)]
def qs37_59 : List (ℕ × ℤ) := unpack 2 0x1f66001c96
def trace37_59 : List (ℤ × ℤ) := [(35757, 1042)]
def qs37_53 : List (ℕ × ℤ) := unpack 9 0x24240022f4001fd2001e08001d36001afe0019b00017f40015fa
def trace37_53 : List (ℤ × ℤ) := [(36428, 4579)]
def qs37_47 : List (ℕ × ℤ) := unpack 19 0x2d5e0028c000276a0023e40021de0020f0001e70001cf8001b040018ca0017ce00175800167800160e0015460012ee00125a00118c00114c
def trace37_47 : List (ℤ × ℤ) := [(37202, 9406)]
def qs37_43 : List (ℕ × ℤ) := unpack 28 0x37ec003196002c8c002b1600273a002504002400002144001faa001d88001b18001a0600198400189000181c0017420014b200141000132e0012e80011a20011680010bc001020000fbc000f30000eae000e84
def trace37_43 : List (ℤ × ℤ) := [(38070, 13877)]
def qs37_41 : List (ℕ × ℤ) := unpack 33 0x401a003aa6003402002eb8002d300029240026d20025c20022e4002136001ef8001c6a001b4a001ac20019c200194a0018640015b400150a00141e0013d400128000124000118e0010e8001080000fee000f66000f3a000e6e000e48000dfe000dda
def trace37_41 : List (ℤ × ℤ) := [(39007, 17146)]
def qs37_37 : List (ℕ × ℤ) := unpack 41 0x4a800047080040fc0039a20033c4003212002d96002b040029d80026aa0024cc002252001f7c001e3e001da8001c8c001c06001b0800180c00175000164a0015f800148000143a0013740012bc00124a0011a80011100010e0000ffe000fd2000f80000f58000e7a000db2000d74000d56000d1c000cc6000cac
def trace37_37 : List (ℤ × ℤ) := [(40079, 22813)]
def qs37_31 : List (ℕ × ℤ) := unpack 42 0x62880058ec0054c8004d920044ca003dca003bc400366a0033580031f0002e26002bec0028f6002594002418002364002212002172002042001cb4001bd4001a9c001a3a00187600182400173800165c0015d400151200145e0014240013160012e200128000125200114600105800100e000fea000fa4000f40000f20
def trace37_31 : List (ℤ × ℤ) := [(41406, 30217)]
def qs37_29 : List (ℕ × ℤ) := unpack 43 0x7db6006954005f0e005aa20052ea00498800420e003fe2003a2a0036e4003562003154002ef4002bca00282c0026960025d600246c0023c000227c001eae001dc0001c72001c08001a260019ce0018d20017e80017560016860015c40015880014660014300013c800139400127800117800112a0011040010b800104e00102a
def trace37_29 : List (ℤ × ℤ) := [(42880, 36207)]
def qs37_23 : List (ℕ × ℤ) := unpack 44 0xa972009e820084ce0077da00724600688c005cb600534800508e004956004534004350003e32003b340037360032a80030a6002fb4002dec002d14002b7c0026b00025820023de00235a0020fa00208a001f4c001e24001d6c001c66001b72001b260019ba0019740018f00018b00017480016080015a400157400151600148e001462
def trace37_23 : List (ℤ × ℤ) := [(44831, 51648)]
def qs37_19 : List (ℕ × ℤ) := unpack 45 0x102a000cd1e00bfe200a0c4009114008a56007e9000703c0064d20061820058c80053c600517c004b4a0047aa0042d6003d52003ae40039c00037960036920034a4002ed6002d68002b6a002aca0027ec0027640025e200247e00239e00226200213a0020dc001f24001ed2001e30001de4001c30001aac001a340019f80019860018e20018ae
def trace37_19 : List (ℤ × ℤ) := [(47322, 72059)]
def qs40_83 : List (ℕ × ℤ) := unpack 1 0x3856
def trace40_83 : List (ℤ × ℤ) := [(32635, 901)]
def qs40_79 : List (ℕ × ℤ) := unpack 6 0x3f78003b3000365000342800332600313c
def trace40_79 : List (ℤ × ℤ) := [(33081, 5301)]
def qs40_73 : List (ℕ × ℤ) := unpack 11 0x482a0044b000400e003ac600387200375a00354800344e003274002ce4002b84
def trace40_73 : List (ℤ × ℤ) := [(33564, 10033)]
def qs40_71 : List (ℕ × ℤ) := unpack 14 0x504c004a320046a00041dc003c6e003a0a0038e80036c80035c60033e0002e28002cbe002ac8002a2c
def trace40_71 : List (ℤ × ℤ) := [(34061, 13103)]
def qs40_67 : List (ℕ × ℤ) := unpack 21 0x577c005518004ea0004ad60045cc00400a003d80003c4e003a0e0038fc0036f80030e8002f6a002d56002cb00029b000292200279000261c0025320023e8
def trace40_67 : List (ℤ × ℤ) := [(34585, 19373)]
def qs40_61 : List (ℕ × ℤ) := unpack 33 0x65d4006018005d7600565c005234004ca800465600438c00423e003fc4003e98003c600035b80034140031cc003116002dca002d2e002b740029da0028da00277000261c0025b20023b800235a0022a2002248002056001e98001e0e001dca001d48
def trace40_61 : List (ℤ × ℤ) := [(35161, 29540)]
def qs40_59 : List (ℕ × ℤ) := unpack 38 0x73a400694800635a0060a200594a0054fc004f420048b80045d800447c0041ec0040b6003e6c00378a0035d800337c0032be002f58002eb6002cee002b46002a3c0028c60027680026f80024ee00248c0023ce00237200216e001fa2001f12001ecc001e46001d84001d44001c1a001b72
def trace40_59 : List (ℤ × ℤ) := [(35757, 34932)]
def qs40_53 : List (ℕ × ℤ) := unpack 55 0x85180080bc007534006e9a006b92006366005e9c00583a0050f4004dc0004c3c00496400480a00457e003dd4003bf000395000387e0034b400340000320400302c002f04002d64002bde002b6200291c0028b00027dc00277600253600233600229800224a0021b40020da002094001f48001e8e001dda001d30001cfa001c58001bf2001bbe001acc0019940019400019160018c40017b800174c0016a000168000163e
def trace40_53 : List (ℤ × ℤ) := [(36428, 49267)]
def qs40_47 : List (ℕ × ℤ) := unpack 59 0xa71400961600912a00842a007cb800794e007016006ab000637e005b4a0057ac0055f80052c200513c004e5c0045ba0043980040a2003fb4003b6e003aa400386600365200350600332e0031780030ec002e5c002de0002cf2002c7e0029f60027b40027020026aa00260000250c0024be0023460022740021aa0020ea0020ac001ff6001f82001f4a001e38001cd8001c78001c4a001bee001ac0001a4600198400195e0019140018aa0018200017bc
def trace40_47 : List (ℤ × ℤ) := [(37202, 61052)]
def qs40_43 : List (ℕ × ℤ) := unpack 60 0xcdf000b69e00a40c009eac009076008852008496007a8400749c006cc00063c8005fd4005df8005a740058cc0055a6004c360049e20046a60045a20040f4004018003da6003b600039f40037f20036120035780032ac0032260031200030a2002dde002b66002aa2002a4400298a00287e00282800268e0025a80024cc0023fa0023b60022f0002270002232002108001f86001f1e001eec001e88001d3c001cb8001be4001bba001b6a001af6001a5e0019f2
def trace40_43 : List (ℤ × ℤ) := [(38070, 72319)]
def qs40_41 : List (ℕ × ℤ) := unpack 61 0xec1200d7fa00bf8800ac0c00a668009782008ef8008b0e00807e007a4c00720e0068a600648000628e005ede005d200059d4004fee004d7c004a1800490600442000433a0040a8003e46003cc8003aac0038b400381400352400349800338600330200301c002d84002cb8002c54002b90002a78002a1e00287000277e0026980025bc0025740024a40024200023de0022a40021100020a200206e002004001eaa001e1e001d40001d16001cc0001c46001ba8001b36
def trace40_41 : List (ℤ × ℤ) := [(39007, 82488)]
def qs40_37 : List (ℕ × ℤ) := unpack 62 0x1125a01059800ef5400d43c00bea600b86600a7e2009e6e009a16008e62008786007e620073f6006f5e006d3400692000673200638a0058920055de00521a0050ec004b7e004a7e0047a400450200435a004104003ed6003e24003ae4003a4800391800388600354e00327000318c00311e003046002f10002eac002cd0002bc4002ac40029d000298200289a0028060027be0026640024a200242a0023f000237c0021fa00216000206a00203a001fdc001f54001ea6001e28
def trace40_37 : List (ℤ × ℤ) := [(40079, 99676)]
def qs40_31 : List (ℕ × ℤ) := unpack 63 0x16adc01477401383a011da600fd5000e38e00dc1800c86200bd1800b7ea00a9f200a1c00096da008a680084ec008258007d78007b2c0076ce0069b600667c0061fe006096005a1a0058e800558200525c005064004d9a004b00004a2c00464a004590004426004376003fa0003c34003b24003aa000399e00382c0037b400357c00343c00330c0031e800318a003076002fc6002f70002dd2002bba002b2a002ae4002a5a00288e0027d60026b00026780026080025640024940023fe
def trace40_31 : List (ℤ × ℤ) := [(41406, 130759)]
def qs40_29 : List (ℕ × ℤ) := unpack 64 0x1cef40183e2015e0a014dc201315a010ec800f33e00eb4600d63400ca2200c49800b5aa00ace800a1400093f4008e18008b560086200083aa007f00007100006d8e0068c000673e006050005f0a005b6800580c0055f00052f400502c004f4a004b22004a5c0048d800481e00440400405a003f38003eaa003d98003c0c003b8c00392c0037d600369000355a0034f40033ce0033120032b60030fa002ebe002e24002dda002d46002b5a002a9600295c00291e0028a80027fa00271a002678
def trace40_29 : List (ℤ × ℤ) := [(42880, 154724)]
def qs40_23 : List (ℕ × ℤ) := unpack 65 0x26ffc0247ba01e91201b95a01a4d401810201556c0132b40128a6010e1400fede00f7e200e50e00da0400cb5200ba8c00b32a00afae00a91e00a60200a022008e7c008a2200841400822e0079720077d6007342006f04006c5a0068980065160063f8005ebc005dc2005bda005aee0055c2005124004fb6004f04004da8004bb6004b140048180046680044ce0043440042c6004152004064003ff0003dc2003af0003a2e0039d00039140036aa0035b20034260033d800334200326600314e003082
def trace40_23 : List (ℤ × ℤ) := [(44831, 217732)]
def qs40_19 : List (ℕ × ℤ) := unpack 66 0x3b86602f35a02c29e02500802164601fd6c01d210019d4e01734601671a0146f0013486012c120115480107ea00f62000e1d200d8e200d4ac00ccb800c8f600c1da00ac7a00a736009fe4009d96009302009110008b8600866200832a007e9e007a600079060072ae00717e006f30006e120067d000623a00607e005fa6005e02005ba6005ae400574400553c00534a00516e0050d4004f14004df4004d66004ac200475a00466e0045fc00451a00422c004100003f20003ec4003e0c003d04003bae003aba
def trace40_19 : List (ℤ × ℤ) := [(47322, 300171)]
def qs41_139 : List (ℕ × ℤ) := unpack 6 0xb3bc00b15a00aa9400a44c00a05c009acc
def trace41_139 : List (ℤ × ℤ) := [(28937, 14305)]
def qs41_137 : List (ℕ × ℤ) := unpack 9 0xc37a00b65c00b3f200ad1000a6b200a2b4009d100097cc00961e
def trace41_137 : List (ℤ × ℤ) := [(29199, 21620)]
def qs41_131 : List (ℕ × ℤ) := unpack 15 0xcf6a00cc6e00beb600bc3000b4fe00ae5400aa2800a440009ec0009cfe0094c600933c00903e008eca0086ac
def trace41_131 : List (ℤ × ℤ) := [(29472, 35952)]
def qs41_127 : List (ℕ × ℤ) := unpack 19 0xdfc000d5f200d2de00c4b800c21c00bab200b3d200af8400a96e00a3c000a1f00099760097de0094ca00934a008aea008370008120007ffe
def trace41_127 : List (ℤ × ℤ) := [(29754, 46004)]
def qs41_113 : List (ℕ × ℤ) := unpack 36 0x1036400fb7800f07400ecfe00dd1800da2a00d1d200ca1a00c54200be6c00b80a00b60000ac7800aab000a73800a58a009c200093b800911e008fda008d620089d60088b000833e00802e007d42007a7600798e0076ec00753c00746800706e006b4e0069ec00693e0067ea
def trace41_113 : List (ℤ × ℤ) := [(30070, 83973)]
def qs41_109 : List (ℕ × ℤ) := unpack 44 0x12e3a010ce80104b200f94800f5b200e53400e22a00d98600d18400cc8000c56800beca00bcae00b2ce00b0f200ad5c00ab9e00a1da009924009672009522009292008ee4008db40088100084e20081da007ef4007e04007b4a0079880078ac00748e006f3e006dd0006d1c006bbc00672c00655600626a0061da0060be005f20005d0e
def trace41_109 : List (ℤ × ℤ) := [(30400, 102204)]
def qs41_107 : List (ℕ × ℤ) := unpack 48 0x13f2c0133e00111f001099200fdf000fa4a00e97c00e66600dd9800d56e00d05200c91800c25a00c03600b62400b44200b09800aed200a4e0009c020099420097ec00955000919000905a008a9a00875e008448008154008060007d98007bce007aee0076bc007152006fdc006f26006dbe00691a00673c0064420063ae00628e0060e8005eca005d44005bca005ad6
def trace41_107 : List (ℤ × ℤ) := [(30737, 113585)]
def qs41_103 : List (ℕ × ℤ) := unpack 57 0x151c4014b92013fd4011c920113e20107ce01040200f28e00ef5800e63200ddb800d86a00d0e800c9e800c7ac00bd3800bb4200b77400b59c00ab4800a210009f36009dd2009b1c0097380095f6008ffc008ca000896a00865a00855c00827800809c007fb4007b580075b8007434007376007202006d30006b3e00682600678e0066620064ac00627a0060e4005f5c005e5c005ce8005b08005a2000585c0056400055d80053da005376
def trace41_103 : List (ℤ × ℤ) := [(31084, 134535)]
def qs41_101 : List (ℕ × ℤ) := unpack 63 0x165d401587401522201462a012236011958010d0601092800f75c00f41600eac200e21c00dcb200d50a00cde600cba000c0f600bef800bb1600b93600aeac00a54600a25c00a0f2009e2e009a360098ee0092d6008f68008c2400890200880000850e00832800823c007dca00780e0076820075c0007444006f58006d5e006a3600699a0068680066aa00646c0062ce00613e00603a005ebe005cd6005be8005a1c0057f600578a00558200551e0053f40053320052160050a6004ff2
def trace41_101 : List (ℤ × ℤ) := [(31438, 150013)]
def qs41_97 : List (ℕ × ℤ) := unpack 73 0x17bf80174960166a801601401539e012e2e0124f401181e01141601019000fe2600f47000eb7000e5cc00ddd400d66400d40600c8ec00c6d800c2ce00c0d800b5e000ac1600a90e00a79400a4b400a092009f3c0098e40095520091ea008eaa008d9c008a8a00889200879a0082fa007d00007b64007a9c0079100073f00071e0006e98006df6006cb6006ae60068900066e20065420064320062a60060aa005fb2005dd4005b96005b2800590a0058a000576a0056a00055780053f800533e0052e200522c00501e004ecc004e28004ce8004c4a004b640049a8
def trace41_97 : List (ℤ × ℤ) := [(31808, 174253)]
def qs41_89 : List (ℕ × ℤ) := unpack 98 0x1af32019e1e0196140186e6017fba017224014956013f4801314c012ce80118b60114fe010a6801009a00fa7400f1c400e9aa00e71400dafc00d8b600d45000d22e00c63a00bb9000b84000b6a600b38200af0000ad8c00a6a200a2be009f08009b7c009a560096fe0094d80093ca008ec000883e00867c0085a00083f0007e5c007c1c0078880077d800767c0074820071f6007022006e5c006d34006b8400695a00684e0066420063d200635800610a006098005f46005e6a005d26005b86005aba005a560059900057520055e200552e0053d200532600522c005046004ff8004d50004c76004b16004a4a00498200494000487c0047400046880045d20045980044e800443a0043ca00439200424800414000410c0040a400400c003f78003f46003e26
def trace41_89 : List (ℤ × ℤ) := [(32210, 224671)]
def qs41_83 : List (ℕ × ℤ) := unpack 114 0x1f7ee01ce5e01bc0e01b37001a328019b78018ce601612601565e01475e0142a8012d00012904011daa011326010c9001033e00fa8e00f7ca00ead000e86200e3aa00e16000d48e00c91e00c59200c3da00c07c00bba800ba1800b2ae00ae8200aa8800a6ba00a57e00a1e8009f9a009e7a009912009216009036008f4a008d7a00877e008516008140008082007f0c007cee007a3400783c00765600751a00734a0070f8006fd8006da8006b0a006a8800680e00679400662a00653c0063e20062220061480060de006008005da0005c18005b580059e000592a00581c0056140055c00052e60051fe005084004fa8004ed2004e8a004dba004c66004ba0004ade004aa00049e200492a0048b00048740047120045f80045c00045500044ae00440e0043da0042a400423e0041aa0040e6003ffa003f42003e60003db0003d2e003cb0003c5c003bb8003b3e003aee003a52003a04
def trace41_83 : List (ℤ × ℤ) := [(32635, 266379)]
def qs41_79 : List (ℕ × ℤ) := unpack 115 0x237b802117201e5c801d28a01c97c01b86201b04c01a0fe0173080167b20157f20152fe013c3e01380e012c22012114011a2801106001073e01045600f6b400f42600ef3000ecc800df5200d34e00cf9400cdc400ca3c00c52800c38400bbba00b75800b32a00af2a00ade000aa1c00a7b000a68000a0d200997c00978200968a0094a4008e5c008bd20087ca00870400857c008340008064007e54007c54007b080079220076b0007582007334007074006fec006d54006cd2006b56006a5e0068f200671c0066360065c40064e600625e0060c0005ff8005e6e005dae005c92005a70005a180057180056240054980053b20052d00052860051aa005046004f76004eaa004e66004da0004cde004c5e004c1e004aac0049820049480048d400482800478000474800460400459a0044fc0044300043380042760041880040d0004048003fc2003f6a003ebe003e3e003dea003d46003cf4
def trace41_79 : List (ℤ × ℤ) := [(33081, 292585)]
def qs41_73 : List (ℕ × ℤ) := unpack 116 0x2857e026662023cf6020db401f8e201ef1601dc9401d3d401c346019186018544017436016edc01563c0151b40144cc0138d801315a0126c2011ce00119bc010afa0108360102da01004000f1ac00e4ac00e0a400deae00dada00d55c00d39600cb2800c66a00c1e400bd9000bc2a00b81600b57800b43000ae0a00a61a00a3f600a2ea00a0dc009a0e0097500092f400921c009074008e0a008af20088b600868c008524008316008072007f2a007cac0079b40079200076500075c400742800731c007192006f94006e9c006e22006d30006a740068b40067da00663000656000642e0061e0006180005e42005d38005b8c005a9200599e00594e0058600056de0055fe0055200054d80054020053300052a40052600050d0004f8c004f4e004ed0004e16004d60004d24004bc4004b52004aa80049cc0048be0047ec0046ec0046240045900045000044a00043e600435c00430200424e0041f8
def trace41_73 : List (ℤ × ℤ) := [(33564, 332084)]
def qs41_71 : List (ℕ × ℤ) := unpack 117 0x2ce380297ac0277b0024d1a021c8402071c01fd0801ea0001e10201cffc019cd601903a017eb4017932015fe0015b38014df20141a80139f4012f100124e80121aa011280010fa8010a2401077800f87c00eb1c00e6f800e4f400e10400db5e00d98c00d0e200cc0200c75a00c2e800c17800bd4600ba9400b94400b2f000aac800a89600a78200a564009e66009b9400971800963a00948600920a008edc008c90008a560088e40086c80084100082be008030007d20007c880079a400791600776e00765a0074c40072ba0071ba00713c007044006d74006ba8006ac800691200683c0067000064a200643e0060e8005fd8005e20005d20005c24005bd2005ade00595000586a00578600573c0056600055860054f80054b20053160051ca00518a00510800504a004f8e004f50004de6004d70004cc2004be0004aca0049f20048ea00481e0047860046f20046900045d00045420044e400442e0043d2
def trace41_71 : List (ℤ × ℤ) := [(34061, 358825)]
def qs41_67 : List (ℕ × ℤ) := unpack 118 0x30e8a02f91a02bf4c029d66027046023cca02261a021b6c02074001fdba01ebae01b57c01a82001958c018fb60174e2016ff20161e20154dc014cb20141280136640132f60122e4011fe0011a0801173201075000f92600f4c200f29e00ee7400e87800e68a00dd5a00d83000d34000ce8a00cd0400c89400c5b800c45200bda000b4fa00b2a600b18200af4400a7da00a4de00a01c009f32009d64009ac20097640094f4009298009110008ed4008bf2008a8e0087d800849a0083f80080e8008050007e8e007d6a007bbe0079920078840078000076f80073fe007216007128006f58006e74006d28006aa4006a3a0066b20065920063be0062ae0061a400614c00604a005ea6005db0005cc0005c72005b88005aa2005a0c0059c200580c0056ac0056680055de00551400544e00540e00528e005210005158005066004f42004e5c004d46004c6c004bcc004b2e004ac60049fa0049640049020048400047e0
def trace41_67 : List (ℤ × ℤ) := [(34585, 400132)]
def qs41_61 : List (ℕ × ℤ) := unpack 119 0x38ed4035b820343f603047802df3e02adae027520025c3602507a023a54022fde021c0c01e08401d1d801bd7001b7080199900194240184b2017662016d6c0160be0154ec015128013f80013c300135c60132a80121380111a8010cd4010a7c0105e800ff5600fd3600f32000ed7400e80800e2dc00e12e00dc4e00d92c00d7a200d04600c6c600c43800c2f800c08200b85e00b51400afdc00aeda00ace000a9fc00a64800a39a00a104009f54009ce00099b600982e0095340091a40090f4008d96008cee008b020089c00087ea0085880084600083cc0082ac007f66007d4e007c48007a4a0079520077e40075200074ae0070cc006f90006d8e006c64006b40006ade0069c20067f60066e80065e000658a00648800638c0062e80062960060b6005f34005ee8005e52005d74005c9a005c52005aac005a2400595800585000570e0056120054e00053f000534000529400522200514200509c005030004f5a004ef2
def trace41_61 : List (ℤ × ℤ) := [(35161, 463957)]
def qs41_59 : List (ℕ × ℤ) := unpack 120 0x40a5403adb40378a603604c031ea802f82a02c4ec028a740270b0026490024daa0242d8022e5a01f0ce01e1a201cc8a01c5ea01a77201a1d60191de0183140179ce016cb401607a015c96014a560146e8014046013d0e012b06011aee0115f2011384010eca0107fe0105cc00fb5e00f58000efe600ea8c00e8d000e3c600e08800def200d75600cd8400cae000c99400c70800be9c00bb3800b5d200b4c800b2bc00afbe00abea00a92600a67800a4bc00a232009eec009d56009a420096940095de0092620091b6008fb8008e6c008c84008a0e0088dc00884400871a0083b800818e008080007e70007d6e007bf400791a0078a20074a0007358007146007010006ee2006e7e006d58006b7c006a640069540068fa0067f00066ec0066420065ec0063fc00626e00621e00618400609e005fbe005f72005dc0005d32005c60005b4e005a000058fc0057c00056c80056120055600054ea0054020053580052e800520c00519e
def trace41_59 : List (ℤ × ℤ) := [(35757, 507299)]
def qs41_53 : List (ℕ × ℤ) := unpack 121 0x4a674047f6c04185003dd4003c226037912034e3a03152c02d41602b76a02a9e802906a028460026d9002290a0218280200ac01f94c01d76201d12401bf5e01aee601a4940195fe01886201840c016fba016bec0164880160f2014ce0013af60135680132b6012d720125e00123700117d401114a010b0e01051a01032c00fd9000f9f400f82e00efb600e4c800e1d600e06600dd9000d43200d06a00ca6800c94000c6f800c3a400bf6000bc4c00b95200b76200b48e00b0ea00af2600abba00a7a000a6d400a2f600a234009ffe009e8c009c6e0099b000985a0097b20096660092a0009038008f0c008cc0008ba20089fc0086ce00864a0081d2008066007e18007cc0007b70007b000079ba0077a60076700075400074dc0073b60072940071d6007176006f4e006d92006d3a006c8e006b8e006a94006a4200685c0067be0066d60065a40064320063100061ae00609c005fd2005f0a005e88005d86005cc8005c4a005b54005adc
def trace41_53 : List (ℤ × ℤ) := [(36428, 598599)]
def qs41_47 : List (ℕ × ℤ) := unpack 122 0x5d666053e6e05126a049e22045b8a043cfa03ea9203ba400379ec0330860310300300f602e43602d6a202bcea026fa6025c9a0242200239ce021390020c8601f87a01e5e801da4401c9d201ba7a01b596019eac019a6001920c018e0001775e01632c015ce80159dc0153ec014b640148a4013b8c01342e012d2601266e012442011dee0119dc0117de010e500101fc00feac00fd0a00f9da00ef4800eb0600e44000e2f000e05e00dc9e00d7d000d45600d0fa00cecc00cb9a00c78000c58200c1a600bd0600bc2000b7c400b6ea00b46a00b2c800b06600ad4e00abce00ab1000a99800a55800a2a200a14e009eb8009d76009b9a0098040097700092660090ca008e32008cae008b32008ab40089440086ec0085900084380083c800827a00813400805e007ff4007d84007b8e007b2c007a6a00794a00782e0077d20075ae0074fc0073f600729e0070fc006fb6006e28006cf2006c0c006b2c006a980069760068a00068120066fe006676
def trace41_47 : List (ℤ × ℤ) := [(37202, 718754)]
def qs41_43 : List (ℕ × ℤ) := unpack 123 0x731f006616a05bb4e058b32050c1a04c34e04a1e60447d604130603ccb4037c7c03592203487e032912031a3a02fe1c02a9a80294d80277e6026ed0024502023d5002276802131c02066201f46801e3a201de4a01c54001c08e01b77201b306019a4a018436017d5e017a0a01738c016a380167360158e60150da01492a0141d2013f720138860134140131e60127760119fc01165c01149401111801058a0100e200f97c00f80e00f53e00f12400ebe200e81800e46a00e20800de8c00da1000d7e200d3aa00ce9c00cda000c8dc00c7ee00c53200c36a00c0ce00bd6e00bbca00bafa00b96000b4ba00b1c200b05000ad7c00ac1c00aa1400a62800a58600a004009e42009b6c0099c400982400979c00960800937a0091fc00908600900a008e9e008d38008c4e008bda00893200870e0086a20085cc00849200835e0082f80080a2007fde007ec0007d48007b7e007a1a00786600771400761a00752400748400734600725c0071c2007092006ffe
def trace41_43 : List (ℤ × ℤ) := [(38070, 839835)]
def qs41_41 : List (ℕ × ℤ) := unpack 124 0x83f7c078bca06b1180602e205d06c054b2204feca04dbc0047d4a0445e603fc2803a8040382f203717e03508a0340f803237c02caea02b5140296ba028d3002615a02594802424e022d04021fac020cd201fb3a01f59e01db5c01d66e01cce201c84001ae4c019726018ff8018c7a0185ac017be40178bc0169ba016148015938015186014f080147c601431c0140d20135e00127be0123f0012212011e6a01124c010d6a0105a601042601013400fce800f76400f36a00ef8e00ed0e00e96600e4b200e26a00ddfc00d8b000d7a800d2a800d1ae00ced000ccf200ca3600c6ac00c4f200c41800c26a00bd8c00ba6e00b8ea00b5f200b48000b26000ae4400ad9a00a7d200a5fc00a30000a144009f90009f02009d5a009aac00991c00979200971200959400941c0093260092ac008fe2008da4008d34008c54008b0a0089c600895a0086e800861c0084ee00836400818400800e007e46007ce2007bdc007adc007a320078e40077f000774e007610007574
def trace41_41 : List (ℤ × ℤ) := [(39007, 903635), (77982, 40216)]
def qs41_37 : List (ℕ × ℤ) := unpack 125 0x995e40923c2085ca0076a4a06a93e06715605dda205890805623604f98a04bc2a046a72040d3603e42203d0ca03ac46039b06037a5803183203000202de6002d3ce02a33a029a4a0280d202693c025a7402458e023210022bda020ec002094a01feb401f99201dcd201c32a01bb3601b75601afcc01a4f601a1760190d401877a017e8a017602017340016b3601660a0163820157600147b801438001416e013d60012ff4012a8a0121f0012046011d0201183e011224010dba0109740106b00102a200fd6c00fae400f5fc00f01e00eefa00e96e00e85a00e52c00e31c00e01200dc2600da3e00d94c00d77000d20a00ce9600cce800c99e00c80400c5a800c11a00c05e00b9f800b7ee00b4a000b2b200b0d000b03200ae5c00ab6400a9a800a7f600a76600a5be00a42000a31000a288009f70009cf4009c78009b80009a120098aa00983400957e00949c00934e009198008f84008de6008bee008a620089400088240087680085f60084e60084340082d4008226
def trace41_37 : List (ℤ × ℤ) := [(40079, 987790), (80136, 135679)]
def qs41_31 : List (ℕ × ℤ) := unpack 126 0xcad780b70d60ae89c09faf208d9b407f34c07b090070046069b4c066cf605f00805a6c605453c04d5f604a4ee048dd8046244044dac0426ac03b1880394a8036c82035fe60325ec031b3e02fcda02e0b202cf0e02b61e029eda0297700274b4026e3002618e025b6e02391c021a7c0210fe020c6002036001f66e01f24401de6a01d33e01c89601be6601bb1a01b18201ab5601a8500199d601872401821e017fa6017ace016ac8016452015a0e01581201542c014e7c0147320141ee013cd60139880134b2012e78012b74012598011e96011d3a01169c011552011188010f10010b700106c201047a01035a01012200fab000f69200f49000f0a400eeba00ebea00e67c00e59a00ddf600db8600d79600d54a00d30a00d24c00d01c00cc9000ca8000c87800c7cc00c5d400c3e400c29e00c1fe00be4e00bb5600bac000b99800b7e400b63800b5aa00b26c00b15e00afd000adc600ab4c00a95e00a70200a52c00a3d200a27e00a19e009fe4009ea0009dca009c26009b58
def trace41_31 : List (ℤ × ℤ) := [(41406, 1172418), (82807, 278735)]
def qs41_29 : List (ℕ × ℤ) := unpack 127 0x102cc60d8d4c0c3ad40ba9360aab260975f6087fa8083854077be0070ff006de680658dc060a8e05a24a052b5604f6ee04de4004afaa0499a6046ff603f2bc03d3e003a8f6039b7a035d8003521603319a0313820300a402e5fc02cd1e02c53002a010029918028b9802850a02605c023f9e02357a02308a0226ea0219160214a001ff6801f37801e81201dd3001d9aa01cf6801c8ce01c59401b61a01a21e019cbe019a1a0194ee0183ce017ce60171ec016fce016ba201658e015dc40158220152b0014f260149fc01435401401c0139d801325a0130e60129d40128720124660121c2011de20118e201167201153e0112de010bfa01079401056e01013e00ff3200fc3000f66000f57000ed4400eaaa00e67400e40000e19800e0ce00de7600daac00d87600d64c00d59400d37800d16600d00a00cf5e00cb6c00c84000c7a200c66600c49200c2c800c23200beba00bd9a00bbf000b9c400b71c00b50c00b28800b09000af1e00adb200acc200aaec00a99000a8ac00a6ec00a60e
def trace41_29 : List (ℤ × ℤ) := [(42880, 1208057), (85767, 398211), (128649, 86700)]
def qs41_23 : List (ℕ × ℤ) := unpack 126 0x1116540f6b900eb3f60d739e0bedc60ab73a0a5d48096fac08e79408a9200800bc079e00071a8a06848e06427a06235c05e89e05ccdc05984c04fa6804d37e049d62048c64043e3e042fda0406e403e0f203c92803a78c038830037e32034f6203469a033592032d5002ff1002d5c802c8fe02c2c402b6a202a532029f940284d20275c40267660259ac02553a02484c023ffa023be8022862020f3202086a02051801fe9001e8f801e04401d26c01cfc001ca7e01c2d601b90201b1ea01ab0a01a69401a0100197ae01939c018bb80182460180700177840175c80170ac016d58016876016228015f14015d90015a920151e4014c560149a20144580141c4013dfa0136a6013576012b2a0127e2012292011f7a011c72011b720118800113b80110ee010e32010d4c010aa201080601065001057801007e00fc7e00fbb600fa2600f7da00f59800f4da00f07c00ef1000ecf800ea3800e6e200e44600e11a00dea000dcce00db0200d9d400d78200d5ce00d4ae00d27600d160
def trace41_23 : List (ℤ × ℤ) := [(44831, 1395739), (89668, 625343), (134498, 95757)]
def qs41_19 : List (ℕ × ℤ) := unpack 126 0x11cc601048980e70ae0cf8be0c8bde0b6c3c0ac77e0a7be409b00c09388808996407e3d60793d6076e2c07271007057806c5d60606b405d79a05961a0581860522ec05118204dfec04b1fc049532046c8204468c043a740401c603f72603e28803d88a03a08c036e94035f1a0357900348e00333c4032cf6030c9202fa5802e8f402d85602d2f602c34e02b93c02b44e029cae027e300275fa0271f4026a0e024fea02456002349e023162022b060221be0215da020d440204f201ff8c01f7a801ed8201e89601df0801d39801d16001c69401c47a01be4a01ba4401b45a01acb601a8fe01a72801a38801990601924e018f060188a20185820180ea01780c01769c016a2601662c015fbe015c0001585401571e01538e014dc4014a640147140145fe0142c6013f9c013d8a013c8401367e0131a60130b4012ed0012c0801294e0128660125bd01231e012166011eda011b8801177e0114560112c901107e010d7e010b4a01091e0107b00104e20102d001017400fec600fd74
def trace41_19 : List (ℤ × ℤ) := [(47322, 1664783), (94649, 592439), (141971, 201611)]
end OrdinaryHardData
end

section
namespace OrdinaryPrimeCount

theorem certified_row {x cut b p : ℕ} {qs : List (ℕ × ℤ)} {cs : List (ℤ × ℤ)} {z : ℤ}
    (hb : b ≤ 2700) (hp : p-1 ≤ 900)
    (hperm : (originalQueries x cut b p).Perm qs)
    (hcheck : checkRun 14 (trialList (p-1)) qs 0 0 cs = true)
    (hbound : ∀ q ∈ qs, 0 < q.1 ∧ q.1 ≤ cs.length*262144)
    (htotal : totalValue cs = z) : hardRow x cut b p = z := by
  rw [originalQueries_eq hb] at hperm
  apply hardRow_of_perm hperm
  have hs := checked_run (trial_spec (p-1) hp).1 (trial_spec (p-1) hp).2
    (by decide : 2^14 < 65535) (phi_zero (p-1)) hcheck
  have he : slice qs 0 (cs.length*262144) = qs := by
    apply List.filter_eq_self.mpr
    intro q hq
    exact decide_eq_true (hbound q hq)
  simpa only [Nat.zero_add, show 16*2^14=262144 from rfl,he,htotal] using hs.2

def RowCert (x cut b p : ℕ) (qs : List (ℕ × ℤ)) (cs : List (ℤ × ℤ)) (z : ℤ) : Prop :=
  (originalQueries x cut b p).Perm qs ∧ checkRun 14 (trialList (p-1)) qs 0 0 cs = true ∧
    (∀ q ∈ qs, 0 < q.1 ∧ q.1 ≤ cs.length*262144) ∧ totalValue cs = z

instance (x cut b p : ℕ) (qs : List (ℕ × ℤ)) (cs : List (ℤ × ℤ)) (z : ℤ) :
    Decidable (RowCert x cut b p qs cs z) := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

lemma row_cert {x cut b p : ℕ} {qs : List (ℕ × ℤ)} {cs : List (ℤ × ℤ)} {z : ℤ}
    (hb : b ≤ 2700) (hp : p-1 ≤ 900) (hc : RowCert x cut b p qs cs z) :
    hardRow x cut b p = z := certified_row hb hp hc.1 hc.2.1 hc.2.2.1 hc.2.2.2

end OrdinaryPrimeCount
end

section
namespace OrdinaryHardProof
open OrdinaryPrimeCount OrdinaryHardData
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h23_113 : hardRow 187021165 571 571 113 = 1524 :=
  row_cert (qs:=qs23_113) (cs:=trace23_113) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h23_109 : hardRow 187021165 571 571 109 = 7782 :=
  row_cert (qs:=qs23_109) (cs:=trace23_109) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h23_107 : hardRow 187021165 571 571 107 = 12560 :=
  row_cert (qs:=qs23_107) (cs:=trace23_107) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h23_103 : hardRow 187021165 571 571 103 = 19032 :=
  row_cert (qs:=qs23_103) (cs:=trace23_103) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h23_101 : hardRow 187021165 571 571 101 = 25347 :=
  row_cert (qs:=qs23_101) (cs:=trace23_101) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h23_97 : hardRow 187021165 571 571 97 = 33550 :=
  row_cert (qs:=qs23_97) (cs:=trace23_97) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h23_89 : hardRow 187021165 571 571 89 = 50235 :=
  row_cert (qs:=qs23_89) (cs:=trace23_89) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h23_83 : hardRow 187021165 571 571 83 = 66997 :=
  row_cert (qs:=qs23_83) (cs:=trace23_83) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h23_79 : hardRow 187021165 571 571 79 = 82192 :=
  row_cert (qs:=qs23_79) (cs:=trace23_79) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h23_73 : hardRow 187021165 571 571 73 = 107059 :=
  row_cert (qs:=qs23_73) (cs:=trace23_73) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h23_71 : hardRow 187021165 571 571 71 = 120180 :=
  row_cert (qs:=qs23_71) (cs:=trace23_71) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h23_67 : hardRow 187021165 571 571 67 = 139016 :=
  row_cert (qs:=qs23_67) (cs:=trace23_67) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h23_61 : hardRow 187021165 571 571 61 = 161524 :=
  row_cert (qs:=qs23_61) (cs:=trace23_61) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h23_59 : hardRow 187021165 571 571 59 = 177229 :=
  row_cert (qs:=qs23_59) (cs:=trace23_59) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h23_53 : hardRow 187021165 571 571 53 = 210069 :=
  row_cert (qs:=qs23_53) (cs:=trace23_53) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h23_47 : hardRow 187021165 571 571 47 = 253642 :=
  row_cert (qs:=qs23_47) (cs:=trace23_47) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h23_43 : hardRow 187021165 571 571 43 = 298230 :=
  row_cert (qs:=qs23_43) (cs:=trace23_43) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h23_41 : hardRow 187021165 571 571 41 = 337145 :=
  row_cert (qs:=qs23_41) (cs:=trace23_41) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h23_37 : hardRow 187021165 571 571 37 = 403495 :=
  row_cert (qs:=qs23_37) (cs:=trace23_37) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h23_31 : hardRow 187021165 571 571 31 = 523847 :=
  row_cert (qs:=qs23_31) (cs:=trace23_31) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h23_29 : hardRow 187021165 571 571 29 = 614109 :=
  row_cert (qs:=qs23_29) (cs:=trace23_29) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h23_23 : hardRow 187021165 571 571 23 = 857198 :=
  row_cert (qs:=qs23_23) (cs:=trace23_23) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h23_19 : hardRow 187021165 571 571 19 = 1033872 :=
  row_cert (qs:=qs23_19) (cs:=trace23_19) (by decide) (by decide) (by decide +kernel)
end OrdinaryHardProof
end

section
namespace OrdinaryPrimeCount

def Scored (x cut b : ℕ) : List (ℕ × ℤ) → Prop
  | [] => True
  | z::zs => hardRow x cut b z.1 = z.2 ∧ Scored x cut b zs

def rowLookup (p : ℕ) : List (ℕ × ℤ) → ℤ
  | [] => 0
  | z::zs => if p=z.1 then z.2 else rowLookup p zs

lemma scored_lookup {x cut b p : ℕ} {xs : List (ℕ × ℤ)}
    (hs : Scored x cut b xs) (hp : p ∈ xs.map Prod.fst) :
    hardRow x cut b p = rowLookup p xs := by
  induction xs with
  | nil => simp at hp
  | cons z zs ih =>
    by_cases h : p=z.1
    · subst p
      simpa [rowLookup] using hs.1
    · rw [rowLookup,if_neg h]
      apply ih hs.2
      simpa [h] using hp

lemma rowLookup_zero (p : ℕ) (xs : List (ℕ × ℤ)) (hp : p ∉ xs.map Prod.fst) : rowLookup p xs = 0 := by
  induction xs with
  | nil => rfl
  | cons z zs ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at hp
    rw [rowLookup,if_neg hp.1,ih hp.2]

lemma hard_from_scores {x cut a b : ℕ} {xs : List (ℕ × ℤ)} {z : ℤ}
    (ha : a ≤ b) (hb : b ≤ 2700) (hs : Scored x cut b xs)
    (hz : ∀ p ∈ fastStages a b, p ∉ xs.map Prod.fst → originalQueries x cut b p = [])
    (hn : ((fastStages a b).map (fun p => rowLookup p xs)).sum = z) :
    hardTotal x cut a b = z := by
  have he : ∀ p ∈ fastStages a b, hardRow x cut b p = rowLookup p xs := by
    intro p hp
    by_cases hm : p ∈ xs.map Prod.fst
    · exact scored_lookup hs hm
    · rw [rowLookup_zero p xs hm]
      have hempty := hz p hp hm
      rw [originalQueries_eq hb] at hempty
      apply hardRow_of_perm (xs := [])
      · simpa only [hempty] using (List.Perm.refl ([] : List (ℕ × ℤ)))
      · rfl
  unfold hardTotal
  rw [←stage_sum _ ha,fastStages_eq hb]
  calc
    ((fastStages a b).map (hardRow x cut b)).sum =
        ((fastStages a b).map (fun p => rowLookup p xs)).sum := by
      congr 1
      exact List.map_congr_left he
    _ = z := hn
end OrdinaryPrimeCount
end

section
/-! A product-size omission bound for the ordinary Legendre sieve.
The sieve and its invariant are adapted from Krgrocon's accepted A321727
proof, https://github.com/lefttosolve2/open-math-agents/pull/27125.
-/
namespace OrdinaryPrimeCount

lemma advance_high {p cut q : ℕ} (hq : p < q)
    {ts : List SignedProduct} (ht : ∀ dc ∈ ts, dc.1 = 1 ∨ p < dc.1) :
    ∀ dc ∈ advanceTerms cut ts q, dc.1 = 1 ∨ p < dc.1 := by
  intro dc hd
  rcases List.mem_append.mp hd with hd | hd
  · exact ht dc hd
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hd).1
    right
    change p < e.1 * q
    rcases ht e he with he | he
    · simpa [he] using hq
    · have hq1 : 1 ≤ q := by omega
      exact he.trans_le (by simpa using Nat.mul_le_mul_left e.1 hq1)

lemma fold_high {p cut : ℕ} (ps : List ℕ) (hp : ∀ q ∈ ps, p < q)
    (ts : List SignedProduct) (ht : ∀ dc ∈ ts, dc.1 = 1 ∨ p < dc.1) :
    ∀ dc ∈ ps.foldl (advanceTerms cut) ts, dc.1 = 1 ∨ p < dc.1 := by
  induction ps generalizing ts with
  | nil => exact ht
  | cons q qs ih =>
    exact ih (fun r hr => hp r (List.mem_cons_of_mem _ hr)) _
      (advance_high (hp q (by simp)) ht)

lemma fast_before_high (cut b p : ℕ) :
    ∀ dc ∈ fastTermsBefore cut b p, dc.1 = 1 ∨ p < dc.1 := by
  apply fold_high
  · intro q hq
    simp only [fastStages, List.mem_filter, decide_eq_true_eq] at hq
    exact hq.2.1
  · intro dc hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    subst dc
    exact Or.inl rfl

lemma finished_ge_square {b p : ℕ} (hp : p ≤ b)
    {dc : SignedProduct} (hd : dc ∈ finishedProducts oneWeight b p (fastTermsBefore b b p)) :
    p ^ 2 ≤ dc.1 := by
  obtain ⟨hd, hcut⟩ := List.mem_filter.mp hd
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hd
  have hc : b < e.1 * p := of_decide_eq_true hcut
  change p ^ 2 ≤ e.1 * p
  rcases fast_before_high b b p e he with h | h
  · simp only [h, one_mul] at hc
    omega
  · simpa only [pow_two] using Nat.mul_le_mul_right p h.le

lemma originalQueries_empty_of_fourth {x b p : ℕ} (hp : p ≤ b) (hx : x < p ^ 4) :
    originalQueries x b b p = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro z hz
  obtain ⟨dc, hd, rfl⟩ := List.mem_map.mp hz
  obtain ⟨hd, hbad⟩ := List.mem_filter.mp hd
  simp only [decide_eq_true_eq] at hbad
  have hg := finished_ge_square hp hd
  have hp0 : 0 < p := by
    by_contra! h
    have : p = 0 := by omega
    simp [this] at hx
  have hd0 : 0 < dc.1 := lt_of_lt_of_le (pow_pos hp0 _) hg
  have hmul : p ^ 2 * dc.1 ≤ x := (Nat.le_div_iff_mul_le hd0).mp hbad
  have lower : p ^ 4 ≤ p ^ 2 * dc.1 := by
    calc
      p ^ 4 = p ^ 2 * p ^ 2 := by ring
      _ ≤ p ^ 2 * dc.1 := Nat.mul_le_mul_left _ hg
  omega

lemma hard_from_scores_fourth {x a b r : ℕ} {xs : List (ℕ × ℤ)} {z : ℤ}
    (ha : a ≤ b) (hb : b ≤ 2700) (hx : x < (r+1)^4) (hs : Scored x b b xs)
    (hz : ∀ p ∈ fastStages a r, p ∉ xs.map Prod.fst → originalQueries x b b p = [])
    (hn : ((fastStages a b).map (fun p => rowLookup p xs)).sum = z) :
    hardTotal x b a b = z := by
  apply hard_from_scores ha hb hs _ hn
  intro p hp hn
  have mem := hp
  simp only [fastStages, List.mem_filter, decide_eq_true_eq] at mem
  by_cases hr : p ≤ r
  · apply hz p _ hn
    simp only [fastStages, List.mem_filter, decide_eq_true_eq]
    exact ⟨mem.1, mem.2.1, hr⟩
  · apply originalQueries_empty_of_fourth mem.2.2
    exact hx.trans_le (Nat.pow_le_pow_left (by omega) 4)

end OrdinaryPrimeCount
end

section
namespace OrdinaryHardProof
open OrdinaryPrimeCount
def scores23 : List (ℕ × ℤ) := [(113, 1524), (109, 7782), (107, 12560), (103, 19032), (101, 25347), (97, 33550), (89, 50235), (83, 66997), (79, 82192), (73, 107059), (71, 120180), (67, 139016), (61, 161524), (59, 177229), (53, 210069), (47, 253642), (43, 298230), (41, 337145), (37, 403495), (31, 523847), (29, 614109), (23, 857198), (19, 1033872)]
lemma scored23 : Scored 187021165 571 571 scores23 :=
  ⟨h23_113, ⟨h23_109, ⟨h23_107, ⟨h23_103, ⟨h23_101, ⟨h23_97, ⟨h23_89, ⟨h23_83, ⟨h23_79, ⟨h23_73, ⟨h23_71, ⟨h23_67, ⟨h23_61, ⟨h23_59, ⟨h23_53, ⟨h23_47, ⟨h23_43, ⟨h23_41, ⟨h23_37, ⟨h23_31, ⟨h23_29, ⟨h23_23, ⟨h23_19, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def hard23 : hardTotal 187021165 571 17 571 = 5535834 :=
  hard_from_scores_fourth (r:=116) (xs:=scores23) (by decide) (by decide) (by decide) scored23
    (by decide +kernel) (by decide +kernel)
end OrdinaryHardProof
end

section
namespace OrdinaryCorrection
open Finset OrdinaryPrimeCount

def eval (x b r : ℕ) : ℤ :=
  ∑ p ∈ Ioc b r, if p.Prime then
    (OrdinaryPrefix.countAt (x / p) : ℤ) - OrdinaryPrefix.countAt (p - 1) else 0

lemma eval_eq {x b r : ℕ} (hr : r ≤ 7000000) (hx : x / (b + 1) ≤ 7000000) :
    eval x b r = semiprimeCorrection x b r := by
  unfold eval semiprimeCorrection
  apply sum_congr rfl
  intro p hp
  obtain ⟨hbp, hpr⟩ := mem_Ioc.mp hp
  by_cases hprime : p.Prime
  · rw [if_pos hprime, if_pos hprime, oneWeight, one_mul,
      OrdinaryPrefix.countAt_eq ((Nat.div_le_div_left hbp (Nat.succ_pos b)).trans hx),
      OrdinaryPrefix.countAt_eq (by omega), primeWeight_eq, primeWeight_eq]
  · simp [hprime]

end OrdinaryCorrection

namespace OrdinaryCorrection
open Finset OrdinaryPrimeCount

lemma prime_rank_sum (r : ℕ) :
    (∑ p ∈ Nat.primesLE r, Nat.primeCounting (p - 1)) =
      ∑ i ∈ range (Nat.primeCounting r), i := by
  induction r with
  | zero => simp [Nat.primesLE, Nat.primesBelow]
  | succ r ih =>
    by_cases hp : (r + 1).Prime
    · have hc : Nat.primeCounting (r+1) = Nat.primeCounting r + 1 := by
        rw [← Nat.primesLE_card_eq_primeCounting, Nat.primesLE_succ, if_pos hp,
          card_insert_of_notMem (Nat.notMem_primesLE r), Nat.primesLE_card_eq_primeCounting]
      rw [Nat.primesLE_succ, if_pos hp, sum_insert (Nat.notMem_primesLE r), hc,
        sum_range_succ, Nat.add_sub_cancel, ih]
      omega
    · have hc : Nat.primeCounting (r+1) = Nat.primeCounting r := by
        rw [← Nat.primesLE_card_eq_primeCounting, Nat.primesLE_succ, if_neg hp,
          Nat.primesLE_card_eq_primeCounting]
      rw [Nat.primesLE_succ, if_neg hp, hc, ih]

def triangle (n : ℕ) : ℤ := (n * (n-1) / 2 : ℕ)

lemma prime_rank_sum_int (r : ℕ) :
    (∑ p ∈ Nat.primesLE r, (Nat.primeCounting (p-1) : ℤ)) =
      triangle (Nat.primeCounting r) := by
  rw [← Nat.cast_sum, prime_rank_sum, sum_range_id]
  rfl

lemma interval_prime_rank_sum {b r : ℕ} (hbr : b ≤ r) :
    (∑ p ∈ Ioc b r, if p.Prime then (Nat.primeCounting (p-1) : ℤ) else 0) =
      triangle (Nat.primeCounting r) - triangle (Nat.primeCounting b) := by
  rw [← sum_filter]
  have hs : (Ioc b r).filter Nat.Prime = (Nat.primesLE r).filter (fun p => b < p) := by
    ext p
    simp only [mem_filter, mem_Ioc, Nat.mem_primesLE]
    tauto
  have hc : (Nat.primesLE r).filter (fun p => ¬ b < p) = Nat.primesLE b := by
    ext p
    simp only [mem_filter, Nat.mem_primesLE, not_lt]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.trans hbr,h.2⟩,h.1⟩⟩
  have h := sum_filter_add_sum_filter_not (Nat.primesLE r) (fun p => b < p)
    (fun p => (Nat.primeCounting (p-1) : ℤ))
  rw [hc, prime_rank_sum_int, prime_rank_sum_int] at h
  rw [hs]
  omega

lemma correction_positive {x b r : ℕ} (hbr : b ≤ r) :
    semiprimeCorrection x b r =
      (∑ p ∈ (Ioc b r).filter Nat.Prime, (Nat.primeCounting (x/p) : ℤ)) -
      (triangle (Nat.primeCounting r) - triangle (Nat.primeCounting b)) := by
  have h := interval_prime_rank_sum hbr
  rw [sum_filter]
  unfold semiprimeCorrection
  simp only [oneWeight, one_mul, primeWeight_eq]
  rw [← h, ← sum_sub_distrib]
  apply sum_congr rfl
  intro p _
  split_ifs <;> ring

end OrdinaryCorrection
end

section
namespace OrdinaryCorrection
open Finset OrdinaryPrefix SunPrimePermutation SunPrimeNumeric

/-- A bounded prime test from the three existing verified sieve windows. -/
def primeTest (p : ℕ) : Bool :=
  if p < 65 then decide p.Prime else if p ≤ 4096 then firstMask.testBit (p-65)
  else (primeMask 0).testBit (p-4097)

lemma primeTest_correct {p : ℕ} (hp : p ≤ 129023) : primeTest p = true ↔ p.Prime := by
  unfold primeTest
  split_ifs with hs hm
  · simp
  · have hd : ∀ q, q ∈ firstDivisors ↔ q.Prime ∧ q ≤ 64 := by
      intro q
      simp only [firstDivisors,List.mem_filter,ds2700_correct,decide_eq_true_eq]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans (by decide)⟩,h.2⟩⟩
    have h := roughMask_prime_iff hd (by decide : 1 < 65) (by decide : 64 < 65) (by decide : 65+4096 ≤ (64+1)^2)
      (show p-65 < 4096 by omega)
    change (roughMask 65 4096 firstDivisors).testBit (p-65) = true ↔ p.Prime
    simpa only [show 65+(p-65)=p by omega] using h
  · have h := roughMask_prime_iff ds2700_correct (by decide : 1 < 4097)
      (by decide : 2700 < 4097) (by decide : 4097+262144 ≤ (2700+1)^2)
      (show p-4097 < 262144 by omega)
    change (roughMask 4097 262144 ds2700).testBit (p-4097) = true ↔ p.Prime
    simpa only [show 4097+(p-4097)=p by omega] using h

def intervalPrimes (b r : ℕ) : List ℕ :=
  (List.range' (b+1) (r-b)).filter primeTest

def positiveQueries (x b r : ℕ) : List ℕ := (intervalPrimes b r).map (x / ·)

lemma intervalPrimes_mem {b r p : ℕ} (hr : r ≤ 129023) :
    p ∈ intervalPrimes b r ↔ p ∈ (Ioc b r).filter Nat.Prime := by
  simp only [intervalPrimes,List.mem_filter,List.mem_range'_1,mem_filter,mem_Ioc]
  constructor
  · rintro ⟨⟨lo,hi⟩,ht⟩
    have hpr : p ≤ r := by omega
    exact ⟨⟨by omega,hpr⟩,(primeTest_correct (hpr.trans hr)).mp ht⟩
  · rintro ⟨⟨lo,hi⟩,ht⟩
    exact ⟨⟨by omega,by omega⟩,(primeTest_correct (hi.trans hr)).mpr ht⟩

lemma intervalPrimes_nodup (b r : ℕ) : (intervalPrimes b r).Nodup :=
  (List.nodup_range' (s := b+1) (n := r-b)).filter _

lemma positiveQueries_sum {x b r : ℕ} (hr : r ≤ 129023) :
    ((positiveQueries x b r).map (fun v => (Nat.primeCounting v : ℤ))).sum =
      ∑ p ∈ (Ioc b r).filter Nat.Prime, (Nat.primeCounting (x/p) : ℤ) := by
  have he : (intervalPrimes b r).toFinset = (Ioc b r).filter Nat.Prime := by
    ext p
    simpa using intervalPrimes_mem hr
  rw [← he, List.sum_toFinset _ (intervalPrimes_nodup b r)]
  simp [positiveQueries,List.map_map,Function.comp_def]

lemma correction_queries {x b r : ℕ} (hbr : b ≤ r) (hr : r ≤ 129023) :
    OrdinaryPrimeCount.semiprimeCorrection x b r =
      ((positiveQueries x b r).map (fun v => (Nat.primeCounting v : ℤ))).sum -
      (triangle (Nat.primeCounting r) - triangle (Nat.primeCounting b)) := by
  rw [correction_positive hbr, positiveQueries_sum hr]

lemma positiveQueries_append (x a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) :
    positiveQueries x a c = positiveQueries x a b ++ positiveQueries x b c := by
  have hs : List.range' (a+1) (c-a) =
      List.range' (a+1) (b-a) ++ List.range' (b+1) (c-b) := by
    simpa only [show a+1+(b-a)=b+1 by omega,
      show (b-a)+(c-b)=c-a by omega] using
      (List.range'_append_1 (s := a+1) (m := b-a) (n := c-b)).symm
  simp only [positiveQueries,intervalPrimes,hs,List.filter_append,List.map_append]

end OrdinaryCorrection
end

section
namespace OrdinaryWeighted
open OrdinaryPrefix

def positiveScore (i : ℕ) (qs : List ℕ) : ℤ :=
  fastScore i (qs.map fun v => (v,(1 : ℤ)))

theorem positiveScore_eq {i : ℕ} (hi : i < 27) (qs : List ℕ)
    (bounds : ∀ v ∈ qs, 4096 < v → edge i ≤ v ∧ v ≤ edge i + width) :
    positiveScore i qs = (qs.map fun v => (Nat.primeCounting v : ℤ)).sum := by
  unfold positiveScore
  rw [fastScore_eq hi]
  · simp [score,List.map_map,Function.comp_def]
  · intro q hq
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hq
    exact bounds v hv

end OrdinaryWeighted
end

section
namespace OrdinaryCorrection
open OrdinaryWeighted OrdinaryPrefix

def chunkCheck (x lo hi block expected : ℕ) : Bool :=
  decide (block < 27) &&
    (positiveQueries x lo hi).all (fun v => decide (v ≤ 4096 ∨
      edge block ≤ v ∧ v ≤ edge block + width)) &&
    decide (positiveScore block (positiveQueries x lo hi) = (expected : ℤ))

lemma chunk_sum {x lo hi block expected : ℕ}
    (ok : chunkCheck x lo hi block expected = true) :
    ((positiveQueries x lo hi).map (fun v => (Nat.primeCounting v : ℤ))).sum = expected := by
  simp only [chunkCheck,Bool.and_eq_true,decide_eq_true_eq] at ok
  have bounds : ∀ v ∈ positiveQueries x lo hi, 4096 < v →
      edge block ≤ v ∧ v ≤ edge block + width := by
    intro v hv hl
    have h := List.all_eq_true.mp ok.1.2 v hv
    simp only [decide_eq_true_eq] at h
    exact h.resolve_left (by omega)
  exact (positiveScore_eq ok.1.1 _ bounds).symm.trans ok.2

end OrdinaryCorrection
end

section
namespace OrdinaryCorrection

structure Chunk where
  hi : ℕ
  block : ℕ
  value : ℕ

def endAt (lo : ℕ) : List Chunk → ℕ
  | [] => lo
  | c :: cs => endAt c.hi cs

def total : List Chunk → ℕ
  | [] => 0
  | c :: cs => c.value + total cs

def chainCheck (x lo : ℕ) : List Chunk → Bool
  | [] => true
  | c :: cs => decide (lo ≤ c.hi) && chunkCheck x lo c.hi c.block c.value &&
      chainCheck x c.hi cs

lemma chain_sum {x lo : ℕ} {cs : List Chunk} (h : chainCheck x lo cs = true) :
    lo ≤ endAt lo cs ∧
    ((positiveQueries x lo (endAt lo cs)).map (fun v => (Nat.primeCounting v : ℤ))).sum =
      (total cs : ℤ) := by
  induction cs generalizing lo with
  | nil => simp [endAt,total,positiveQueries,intervalPrimes]
  | cons c cs ih =>
    simp only [chainCheck,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨hl,hs⟩ := ih h.2
    constructor
    · exact h.1.1.trans hl
    · change ((positiveQueries x lo (endAt c.hi cs)).map _).sum = _
      rw [positiveQueries_append x lo c.hi (endAt c.hi cs) h.1.1 hl]
      simp only [List.map_append,List.sum_append,chunk_sum h.1.2,hs,total,Nat.cast_add]

lemma prime_count_of_score {v c : ℕ} (hv : v ≤ 266240)
    (h : OrdinaryWeighted.positiveScore 0 [v] = (c : ℤ)) : Nat.primeCounting v = c := by
  have hs := OrdinaryWeighted.positiveScore_eq (i := 0) (by decide) [v] (by
    intro w hw hl
    simp only [List.mem_singleton] at hw
    subst w
    exact ⟨by simpa [OrdinaryPrefix.edge] using hl.le,by simpa [OrdinaryPrefix.edge,OrdinaryPrefix.width] using hv⟩)
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at hs
  exact_mod_cast hs.symm.trans h

end OrdinaryCorrection
end

section
namespace OrdinaryCorrection
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def c23_0 : chunkCheck 187021165 571 701 1 537307 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def c23_1 : chunkCheck 187021165 701 2111 0 2607789 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def c23_2 : chunkCheck 187021165 2111 3643 0 1273941 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def c23_3 : chunkCheck 187021165 3643 5297 0 849341 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def c23_4 : chunkCheck 187021165 5297 6961 0 637046 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def c23_5 : chunkCheck 187021165 6961 8713 0 510508 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def c23_6 : chunkCheck 187021165 8713 10453 0 426514 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def c23_7 : chunkCheck 187021165 10453 12289 0 366109 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def c23_8 : chunkCheck 187021165 12289 13675 0 244188 = true := by decide +kernel
def rows23 : List Chunk := [
  ⟨701,1,537307⟩,
  ⟨2111,0,2607789⟩,
  ⟨3643,0,1273941⟩,
  ⟨5297,0,849341⟩,
  ⟨6961,0,637046⟩,
  ⟨8713,0,510508⟩,
  ⟨10453,0,426514⟩,
  ⟨12289,0,366109⟩,
  ⟨13675,0,244188⟩]
lemma positive_23 : ((positiveQueries 187021165 571 13675).map (fun v => (Nat.primeCounting v : ℤ))).sum = 7452743 := by
  have h : chainCheck 187021165 571 rows23 = true := by
    simp only [rows23,chainCheck,c23_0,c23_1,c23_2,c23_3,c23_4,c23_5,c23_6,c23_7,c23_8,Bool.and_true]
    decide
  exact (chain_sum h).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma rank_23_b : Nat.primeCounting 571 = 105 :=
  prime_count_of_score (by decide) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma rank_23_r : Nat.primeCounting 13675 = 1614 :=
  prime_count_of_score (by decide) (by decide +kernel)
theorem correction_23 : OrdinaryPrimeCount.semiprimeCorrection 187021165 571 13675 = 6156512 := by
  rw [correction_queries (by decide) (by decide),positive_23,rank_23_r,rank_23_b]
  decide
end OrdinaryCorrection
end

section
namespace A247603Certificate
open OrdinaryDirect OrdinaryPrimeCount

private def pieces31 : List Piece := [
  ([2543, 2539, 2531, 2521, 2503, 2477, 2473, 2467, 2459, 2447, 2441, 2437], 1674),
  ([2423, 2417, 2411, 2399, 2393, 2389, 2383, 2381, 2377, 2371, 2357, 2351], 11952),
  ([2347, 2341, 2339, 2333, 2311, 2309, 2297, 2293, 2287, 2281, 2273, 2269], 30692),
  ([2267, 2251, 2243, 2239, 2237, 2221, 2213, 2207, 2203, 2179, 2161, 2153], 59392),
  ([2143, 2141, 2137, 2131, 2129, 2113, 2111, 2099, 2089, 2087, 2083, 2081], 101210),
  ([2069, 2063, 2053, 2039, 2029, 2027, 2017, 2011, 2003, 1999, 1997, 1993], 155049),
  ([1987, 1979, 1973, 1951, 1949, 1933, 1931, 1913, 1907, 1901, 1889, 1879], 224014),
  ([1877, 1873, 1871, 1867, 1861, 1847, 1831, 1823, 1811, 1801, 1789, 1787], 309775),
  ([1783, 1777, 1759, 1753, 1747, 1741, 1733, 1723, 1721, 1709, 1699, 1697], 415525),
  ([1693, 1669, 1667, 1663, 1657, 1637, 1627, 1621, 1619, 1613, 1609, 1607], 542994),
  ([1601, 1597, 1583, 1579, 1571, 1567, 1559, 1553, 1549, 1543, 1531, 1523], 684683),
  ([1511, 1499, 1493, 1489, 1487, 1483, 1481, 1471, 1459, 1453, 1451, 1447], 857033),
  ([1439, 1433, 1429, 1427, 1423, 1409, 1399, 1381, 1373, 1367, 1361, 1327], 1055183),
  ([1321, 1319, 1307, 1303, 1301, 1297, 1291, 1289, 1283, 1279, 1277, 1259], 1315562),
  ([1249, 1237, 1231, 1229, 1223, 1217, 1213, 1201, 1193, 1187, 1181, 1171], 1604277),
  ([1163, 1153, 1151, 1129, 1123, 1117, 1109, 1103, 1097, 1093, 1091, 1087], 1966398),
  ([1069, 1063, 1061, 1051, 1049, 1039, 1033, 1031, 1021, 1019, 1013, 1009], 2376435),
  ([997, 991, 983, 977, 971, 967, 953, 947, 941, 937, 929, 919], 2868134),
  ([911, 907, 887, 883, 881, 877, 863, 859, 857, 853, 839, 829], 3505892),
  ([827, 823, 821, 811, 809, 797, 787, 773, 769, 761, 757, 751], 4266428),
  ([743, 739, 733, 727, 719, 709, 701, 691, 683, 677, 673, 661], 5268508),
  ([659, 653, 647, 643, 641, 631, 619, 617, 613, 607, 601, 599], 6493685),
  ([593, 587, 577, 571, 569, 563, 557, 547, 541, 523, 521, 509], 8059840),
  ([503, 499, 491, 487, 479, 467, 463, 461, 457, 449, 443, 439], 10409884),
  ([433, 431, 421, 419, 409, 401, 397, 389, 383, 379, 373, 367], 13422698),
  ([359, 353, 349, 347, 337, 331, 317, 313, 311, 307, 293, 283], 14442307),
  ([281, 277, 271, 269, 263, 257, 251, 241, 239, 233, 229, 227], 9691013),
  ([223, 211, 199, 197, 193, 191, 181, 179, 173, 167, 163, 157], 1502175),
  ([151, 149, 139, 137, 131, 127, 113, 109, 107, 103, 101, 97], 0),
  ([89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41], 0),
  ([37, 31, 29, 23, 19], 0)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
def easy_31 : easyTotal 16501714563 2545 17 2545 = 91642412 := by
  apply total_pieces (by decide) (by decide) pieces31 (by decide +kernel) _ (by decide)
  intro i
  fin_cases i <;> decide +kernel

end A247603Certificate
end

section
namespace OrdinaryHardProof
open OrdinaryPrimeCount OrdinaryHardData
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h31_353 : hardRow 16501714563 2545 2545 353 = 35672 :=
  row_cert (qs:=qs31_353) (cs:=trace31_353) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h31_349 : hardRow 16501714563 2545 2545 349 = 71683 :=
  row_cert (qs:=qs31_349) (cs:=trace31_349) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h31_347 : hardRow 16501714563 2545 2545 347 = 96184 :=
  row_cert (qs:=qs31_347) (cs:=trace31_347) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h31_337 : hardRow 16501714563 2545 2545 337 = 178799 :=
  row_cert (qs:=qs31_337) (cs:=trace31_337) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h31_331 : hardRow 16501714563 2545 2545 331 = 238300 :=
  row_cert (qs:=qs31_331) (cs:=trace31_331) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h31_317 : hardRow 16501714563 2545 2545 317 = 365503 :=
  row_cert (qs:=qs31_317) (cs:=trace31_317) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h31_313 : hardRow 16501714563 2545 2545 313 = 405037 :=
  row_cert (qs:=qs31_313) (cs:=trace31_313) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h31_311 : hardRow 16501714563 2545 2545 311 = 442486 :=
  row_cert (qs:=qs31_311) (cs:=trace31_311) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h31_307 : hardRow 16501714563 2545 2545 307 = 492182 :=
  row_cert (qs:=qs31_307) (cs:=trace31_307) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h31_293 : hardRow 16501714563 2545 2545 293 = 665332 :=
  row_cert (qs:=qs31_293) (cs:=trace31_293) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h31_283 : hardRow 16501714563 2545 2545 283 = 789840 :=
  row_cert (qs:=qs31_283) (cs:=trace31_283) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h31_281 : hardRow 16501714563 2545 2545 281 = 839685 :=
  row_cert (qs:=qs31_281) (cs:=trace31_281) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h31_277 : hardRow 16501714563 2545 2545 277 = 911539 :=
  row_cert (qs:=qs31_277) (cs:=trace31_277) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h31_271 : hardRow 16501714563 2545 2545 271 = 1012935 :=
  row_cert (qs:=qs31_271) (cs:=trace31_271) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h31_269 : hardRow 16501714563 2545 2545 269 = 1051698 :=
  row_cert (qs:=qs31_269) (cs:=trace31_269) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h31_263 : hardRow 16501714563 2545 2545 263 = 1164080 :=
  row_cert (qs:=qs31_263) (cs:=trace31_263) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h31_257 : hardRow 16501714563 2545 2545 257 = 1278364 :=
  row_cert (qs:=qs31_257) (cs:=trace31_257) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h31_251 : hardRow 16501714563 2545 2545 251 = 1408451 :=
  row_cert (qs:=qs31_251) (cs:=trace31_251) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h31_241 : hardRow 16501714563 2545 2545 241 = 1609043 :=
  row_cert (qs:=qs31_241) (cs:=trace31_241) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h31_239 : hardRow 16501714563 2545 2545 239 = 1679571 :=
  row_cert (qs:=qs31_239) (cs:=trace31_239) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h31_233 : hardRow 16501714563 2545 2545 233 = 1848643 :=
  row_cert (qs:=qs31_233) (cs:=trace31_233) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h31_229 : hardRow 16501714563 2545 2545 229 = 1956812 :=
  row_cert (qs:=qs31_229) (cs:=trace31_229) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h31_227 : hardRow 16501714563 2545 2545 227 = 2029473 :=
  row_cert (qs:=qs31_227) (cs:=trace31_227) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h31_223 : hardRow 16501714563 2545 2545 223 = 2174651 :=
  row_cert (qs:=qs31_223) (cs:=trace31_223) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h31_211 : hardRow 16501714563 2545 2545 211 = 2527078 :=
  row_cert (qs:=qs31_211) (cs:=trace31_211) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h31_199 : hardRow 16501714563 2545 2545 199 = 2923612 :=
  row_cert (qs:=qs31_199) (cs:=trace31_199) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h31_197 : hardRow 16501714563 2545 2545 197 = 3048453 :=
  row_cert (qs:=qs31_197) (cs:=trace31_197) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h31_193 : hardRow 16501714563 2545 2545 193 = 3236859 :=
  row_cert (qs:=qs31_193) (cs:=trace31_193) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h31_191 : hardRow 16501714563 2545 2545 191 = 3370114 :=
  row_cert (qs:=qs31_191) (cs:=trace31_191) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h31_181 : hardRow 16501714563 2545 2545 181 = 3714009 :=
  row_cert (qs:=qs31_181) (cs:=trace31_181) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h31_179 : hardRow 16501714563 2545 2545 179 = 3832272 :=
  row_cert (qs:=qs31_179) (cs:=trace31_179) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h31_173 : hardRow 16501714563 2545 2545 173 = 4048122 :=
  row_cert (qs:=qs31_173) (cs:=trace31_173) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h31_167 : hardRow 16501714563 2545 2545 167 = 4284778 :=
  row_cert (qs:=qs31_167) (cs:=trace31_167) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h31_163 : hardRow 16501714563 2545 2545 163 = 4487858 :=
  row_cert (qs:=qs31_163) (cs:=trace31_163) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h31_157 : hardRow 16501714563 2545 2545 157 = 4766649 :=
  row_cert (qs:=qs31_157) (cs:=trace31_157) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h31_151 : hardRow 16501714563 2545 2545 151 = 5074005 :=
  row_cert (qs:=qs31_151) (cs:=trace31_151) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h31_149 : hardRow 16501714563 2545 2545 149 = 5265690 :=
  row_cert (qs:=qs31_149) (cs:=trace31_149) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h31_139 : hardRow 16501714563 2545 2545 139 = 5787746 :=
  row_cert (qs:=qs31_139) (cs:=trace31_139) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h31_137 : hardRow 16501714563 2545 2545 137 = 6022802 :=
  row_cert (qs:=qs31_137) (cs:=trace31_137) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h31_131 : hardRow 16501714563 2545 2545 131 = 6464833 :=
  row_cert (qs:=qs31_131) (cs:=trace31_131) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h31_127 : hardRow 16501714563 2545 2545 127 = 6847780 :=
  row_cert (qs:=qs31_127) (cs:=trace31_127) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h31_113 : hardRow 16501714563 2545 2545 113 = 7921358 :=
  row_cert (qs:=qs31_113) (cs:=trace31_113) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h31_109 : hardRow 16501714563 2545 2545 109 = 8460031 :=
  row_cert (qs:=qs31_109) (cs:=trace31_109) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h31_107 : hardRow 16501714563 2545 2545 107 = 8879673 :=
  row_cert (qs:=qs31_107) (cs:=trace31_107) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h31_103 : hardRow 16501714563 2545 2545 103 = 9508070 :=
  row_cert (qs:=qs31_103) (cs:=trace31_103) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h31_101 : hardRow 16501714563 2545 2545 101 = 9996532 :=
  row_cert (qs:=qs31_101) (cs:=trace31_101) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h31_97 : hardRow 16501714563 2545 2545 97 = 10735201 :=
  row_cert (qs:=qs31_97) (cs:=trace31_97) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h31_89 : hardRow 16501714563 2545 2545 89 = 12083580 :=
  row_cert (qs:=qs31_89) (cs:=trace31_89) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h31_83 : hardRow 16501714563 2545 2545 83 = 13405357 :=
  row_cert (qs:=qs31_83) (cs:=trace31_83) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h31_79 : hardRow 16501714563 2545 2545 79 = 14590499 :=
  row_cert (qs:=qs31_79) (cs:=trace31_79) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h31_73 : hardRow 16501714563 2545 2545 73 = 16381864 :=
  row_cert (qs:=qs31_73) (cs:=trace31_73) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h31_71 : hardRow 16501714563 2545 2545 71 = 17499571 :=
  row_cert (qs:=qs31_71) (cs:=trace31_71) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h31_67 : hardRow 16501714563 2545 2545 67 = 19282927 :=
  row_cert (qs:=qs31_67) (cs:=trace31_67) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h31_61 : hardRow 16501714563 2545 2545 61 = 22070830 :=
  row_cert (qs:=qs31_61) (cs:=trace31_61) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h31_59 : hardRow 16501714563 2545 2545 59 = 23832514 :=
  row_cert (qs:=qs31_59) (cs:=trace31_59) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h31_53 : hardRow 16501714563 2545 2545 53 = 27765684 :=
  row_cert (qs:=qs31_53) (cs:=trace31_53) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h31_47 : hardRow 16501714563 2545 2545 47 = 31982551 :=
  row_cert (qs:=qs31_47) (cs:=trace31_47) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h31_43 : hardRow 16501714563 2545 2545 43 = 34817006 :=
  row_cert (qs:=qs31_43) (cs:=trace31_43) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h31_41 : hardRow 16501714563 2545 2545 41 = 36362924 :=
  row_cert (qs:=qs31_41) (cs:=trace31_41) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h31_37 : hardRow 16501714563 2545 2545 37 = 40231678 :=
  row_cert (qs:=qs31_37) (cs:=trace31_37) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h31_31 : hardRow 16501714563 2545 2545 31 = 45908718 :=
  row_cert (qs:=qs31_31) (cs:=trace31_31) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h31_29 : hardRow 16501714563 2545 2545 29 = 49095373 :=
  row_cert (qs:=qs31_29) (cs:=trace31_29) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h31_23 : hardRow 16501714563 2545 2545 23 = 56346426 :=
  row_cert (qs:=qs31_23) (cs:=trace31_23) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h31_19 : hardRow 16501714563 2545 2545 19 = 65848060 :=
  row_cert (qs:=qs31_19) (cs:=trace31_19) (by decide) (by decide) (by decide +kernel)
end OrdinaryHardProof
end

section
namespace OrdinaryHardProof
open OrdinaryPrimeCount
def scores31 : List (ℕ × ℤ) := [(353, 35672), (349, 71683), (347, 96184), (337, 178799), (331, 238300), (317, 365503), (313, 405037), (311, 442486), (307, 492182), (293, 665332), (283, 789840), (281, 839685), (277, 911539), (271, 1012935), (269, 1051698), (263, 1164080), (257, 1278364), (251, 1408451), (241, 1609043), (239, 1679571), (233, 1848643), (229, 1956812), (227, 2029473), (223, 2174651), (211, 2527078), (199, 2923612), (197, 3048453), (193, 3236859), (191, 3370114), (181, 3714009), (179, 3832272), (173, 4048122), (167, 4284778), (163, 4487858), (157, 4766649), (151, 5074005), (149, 5265690), (139, 5787746), (137, 6022802), (131, 6464833), (127, 6847780), (113, 7921358), (109, 8460031), (107, 8879673), (103, 9508070), (101, 9996532), (97, 10735201), (89, 12083580), (83, 13405357), (79, 14590499), (73, 16381864), (71, 17499571), (67, 19282927), (61, 22070830), (59, 23832514), (53, 27765684), (47, 31982551), (43, 34817006), (41, 36362924), (37, 40231678), (31, 45908718), (29, 49095373), (23, 56346426), (19, 65848060)]
lemma scored31 : Scored 16501714563 2545 2545 scores31 :=
  ⟨h31_353, ⟨h31_349, ⟨h31_347, ⟨h31_337, ⟨h31_331, ⟨h31_317, ⟨h31_313, ⟨h31_311, ⟨h31_307, ⟨h31_293, ⟨h31_283, ⟨h31_281, ⟨h31_277, ⟨h31_271, ⟨h31_269, ⟨h31_263, ⟨h31_257, ⟨h31_251, ⟨h31_241, ⟨h31_239, ⟨h31_233, ⟨h31_229, ⟨h31_227, ⟨h31_223, ⟨h31_211, ⟨h31_199, ⟨h31_197, ⟨h31_193, ⟨h31_191, ⟨h31_181, ⟨h31_179, ⟨h31_173, ⟨h31_167, ⟨h31_163, ⟨h31_157, ⟨h31_151, ⟨h31_149, ⟨h31_139, ⟨h31_137, ⟨h31_131, ⟨h31_127, ⟨h31_113, ⟨h31_109, ⟨h31_107, ⟨h31_103, ⟨h31_101, ⟨h31_97, ⟨h31_89, ⟨h31_83, ⟨h31_79, ⟨h31_73, ⟨h31_71, ⟨h31_67, ⟨h31_61, ⟨h31_59, ⟨h31_53, ⟨h31_47, ⟨h31_43, ⟨h31_41, ⟨h31_37, ⟨h31_31, ⟨h31_29, ⟨h31_23, ⟨h31_19, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def hard31 : hardTotal 16501714563 2545 17 2545 = 681455050 :=
  hard_from_scores_fourth (r:=358) (xs:=scores31) (by decide) (by decide) (by decide) scored31
    (by decide +kernel) (by decide +kernel)
end OrdinaryHardProof
end

section
namespace OrdinaryCorrection
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def c31_0 : chunkCheck 16501714563 2545 2621 24 3936512 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def c31_1 : chunkCheck 16501714563 2621 2731 23 7594475 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def c31_2 : chunkCheck 16501714563 2731 2857 22 6496145 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def c31_3 : chunkCheck 16501714563 2857 2971 21 5460906 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def c31_4 : chunkCheck 16501714563 2971 3137 20 6354322 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def c31_5 : chunkCheck 16501714563 3137 3307 19 6760054 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def c31_6 : chunkCheck 16501714563 3307 3491 18 7810841 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def c31_7 : chunkCheck 16501714563 3491 3697 17 9015566 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def c31_8 : chunkCheck 16501714563 3697 3929 16 8818203 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def c31_9 : chunkCheck 16501714563 3929 4177 15 8336931 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def c31_10 : chunkCheck 16501714563 4177 4483 14 9471189 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def c31_11 : chunkCheck 16501714563 4483 4831 13 10364791 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def c31_12 : chunkCheck 16501714563 4831 5237 12 11047728 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def c31_13 : chunkCheck 16501714563 5237 5711 11 11948367 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def c31_14 : chunkCheck 16501714563 5711 6277 10 13007404 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def c31_15 : chunkCheck 16501714563 6277 6977 9 14588044 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def c31_16 : chunkCheck 16501714563 6977 7853 8 15617051 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def c31_17 : chunkCheck 16501714563 7853 8971 7 18134166 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def c31_18 : chunkCheck 16501714563 8971 10463 6 21150612 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def c31_19 : chunkCheck 16501714563 10463 12329 5 21224112 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def c31_20 : chunkCheck 16501714563 12329 12547 5 2647148 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def c31_21 : chunkCheck 16501714563 12547 14423 4 18214821 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def c31_22 : chunkCheck 16501714563 14423 15671 4 11795880 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def c31_23 : chunkCheck 16501714563 15671 17579 3 14976371 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def c31_24 : chunkCheck 16501714563 17579 19501 3 13553940 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def c31_25 : chunkCheck 16501714563 19501 20873 3 8746936 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def c31_26 : chunkCheck 16501714563 20873 22721 2 11679195 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def c31_27 : chunkCheck 16501714563 22721 24671 2 10820551 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def c31_28 : chunkCheck 16501714563 24671 26669 2 10045011 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def c31_29 : chunkCheck 16501714563 26669 28619 2 9388841 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def c31_30 : chunkCheck 16501714563 28619 30661 2 8810783 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def c31_31 : chunkCheck 16501714563 30661 31223 2 2511655 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def c31_32 : chunkCheck 16501714563 31223 33181 1 8152994 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def c31_33 : chunkCheck 16501714563 33181 35149 1 7726966 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def c31_34 : chunkCheck 16501714563 35149 37189 1 7326499 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def c31_35 : chunkCheck 16501714563 37189 39233 1 6969627 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def c31_36 : chunkCheck 16501714563 39233 41299 1 6640608 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def c31_37 : chunkCheck 16501714563 41299 43271 1 6355681 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def c31_38 : chunkCheck 16501714563 43271 45377 1 6085153 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def c31_39 : chunkCheck 16501714563 45377 47527 1 5832268 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def c31_40 : chunkCheck 16501714563 47527 49549 1 5602213 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def c31_41 : chunkCheck 16501714563 49549 51631 1 5393970 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def c31_42 : chunkCheck 16501714563 51631 53731 1 5194899 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def c31_43 : chunkCheck 16501714563 53731 55837 1 5010145 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def c31_44 : chunkCheck 16501714563 55837 57839 1 4847864 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def c31_45 : chunkCheck 16501714563 57839 59929 1 4696518 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def c31_46 : chunkCheck 16501714563 59929 61979 1 4195058 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def c31_47 : chunkCheck 16501714563 61979 64081 0 4410853 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def c31_48 : chunkCheck 16501714563 64081 66301 0 4278607 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def c31_49 : chunkCheck 16501714563 66301 68447 0 4153811 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def c31_50 : chunkCheck 16501714563 68447 70621 0 4033244 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def c31_51 : chunkCheck 16501714563 70621 72689 0 3927699 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def c31_52 : chunkCheck 16501714563 72689 74857 0 3822694 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def c31_53 : chunkCheck 16501714563 74857 77047 0 3723036 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def c31_54 : chunkCheck 16501714563 77047 79231 0 3630444 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def c31_55 : chunkCheck 16501714563 79231 81307 0 3538520 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def c31_56 : chunkCheck 16501714563 81307 83459 0 3457268 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def c31_57 : chunkCheck 16501714563 83459 85703 0 3375000 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def c31_58 : chunkCheck 16501714563 85703 87881 0 3296228 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def c31_59 : chunkCheck 16501714563 87881 90073 0 3220250 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def c31_60 : chunkCheck 16501714563 90073 92347 0 3150447 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def c31_61 : chunkCheck 16501714563 92347 94441 0 3083415 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def c31_62 : chunkCheck 16501714563 94441 96587 0 3020737 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def c31_63 : chunkCheck 16501714563 96587 98897 0 2957087 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def c31_64 : chunkCheck 16501714563 98897 101119 0 2898692 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def c31_65 : chunkCheck 16501714563 101119 103333 0 2843504 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def c31_66 : chunkCheck 16501714563 103333 105529 0 2787407 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def c31_67 : chunkCheck 16501714563 105529 107843 0 2735716 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def c31_68 : chunkCheck 16501714563 107843 109987 0 2683861 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def c31_69 : chunkCheck 16501714563 109987 112261 0 2632558 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def c31_70 : chunkCheck 16501714563 112261 114601 0 2585134 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def c31_71 : chunkCheck 16501714563 114601 116827 0 2540771 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def c31_72 : chunkCheck 16501714563 116827 119083 0 2496571 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def c31_73 : chunkCheck 16501714563 119083 121291 0 2453898 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def c31_74 : chunkCheck 16501714563 121291 123493 0 2412981 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def c31_75 : chunkCheck 16501714563 123493 125717 0 2373883 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def c31_76 : chunkCheck 16501714563 125717 128033 0 2335804 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def c31_77 : chunkCheck 16501714563 128033 128458 0 445643 = true := by decide +kernel
def rows31 : List Chunk := [
  ⟨2621,24,3936512⟩,
  ⟨2731,23,7594475⟩,
  ⟨2857,22,6496145⟩,
  ⟨2971,21,5460906⟩,
  ⟨3137,20,6354322⟩,
  ⟨3307,19,6760054⟩,
  ⟨3491,18,7810841⟩,
  ⟨3697,17,9015566⟩,
  ⟨3929,16,8818203⟩,
  ⟨4177,15,8336931⟩,
  ⟨4483,14,9471189⟩,
  ⟨4831,13,10364791⟩,
  ⟨5237,12,11047728⟩,
  ⟨5711,11,11948367⟩,
  ⟨6277,10,13007404⟩,
  ⟨6977,9,14588044⟩,
  ⟨7853,8,15617051⟩,
  ⟨8971,7,18134166⟩,
  ⟨10463,6,21150612⟩,
  ⟨12329,5,21224112⟩,
  ⟨12547,5,2647148⟩,
  ⟨14423,4,18214821⟩,
  ⟨15671,4,11795880⟩,
  ⟨17579,3,14976371⟩,
  ⟨19501,3,13553940⟩,
  ⟨20873,3,8746936⟩,
  ⟨22721,2,11679195⟩,
  ⟨24671,2,10820551⟩,
  ⟨26669,2,10045011⟩,
  ⟨28619,2,9388841⟩,
  ⟨30661,2,8810783⟩,
  ⟨31223,2,2511655⟩,
  ⟨33181,1,8152994⟩,
  ⟨35149,1,7726966⟩,
  ⟨37189,1,7326499⟩,
  ⟨39233,1,6969627⟩,
  ⟨41299,1,6640608⟩,
  ⟨43271,1,6355681⟩,
  ⟨45377,1,6085153⟩,
  ⟨47527,1,5832268⟩,
  ⟨49549,1,5602213⟩,
  ⟨51631,1,5393970⟩,
  ⟨53731,1,5194899⟩,
  ⟨55837,1,5010145⟩,
  ⟨57839,1,4847864⟩,
  ⟨59929,1,4696518⟩,
  ⟨61979,1,4195058⟩,
  ⟨64081,0,4410853⟩,
  ⟨66301,0,4278607⟩,
  ⟨68447,0,4153811⟩,
  ⟨70621,0,4033244⟩,
  ⟨72689,0,3927699⟩,
  ⟨74857,0,3822694⟩,
  ⟨77047,0,3723036⟩,
  ⟨79231,0,3630444⟩,
  ⟨81307,0,3538520⟩,
  ⟨83459,0,3457268⟩,
  ⟨85703,0,3375000⟩,
  ⟨87881,0,3296228⟩,
  ⟨90073,0,3220250⟩,
  ⟨92347,0,3150447⟩,
  ⟨94441,0,3083415⟩,
  ⟨96587,0,3020737⟩,
  ⟨98897,0,2957087⟩,
  ⟨101119,0,2898692⟩,
  ⟨103333,0,2843504⟩,
  ⟨105529,0,2787407⟩,
  ⟨107843,0,2735716⟩,
  ⟨109987,0,2683861⟩,
  ⟨112261,0,2632558⟩,
  ⟨114601,0,2585134⟩,
  ⟨116827,0,2540771⟩,
  ⟨119083,0,2496571⟩,
  ⟨121291,0,2453898⟩,
  ⟨123493,0,2412981⟩,
  ⟨125717,0,2373883⟩,
  ⟨128033,0,2335804⟩,
  ⟨128458,0,445643⟩]
lemma positive_31 : ((positiveQueries 16501714563 2545 128458).map (fun v => (Nat.primeCounting v : ℤ))).sum = 525664777 := by
  have h : chainCheck 16501714563 2545 rows31 = true := by
    simp only [rows31,chainCheck,c31_0,c31_1,c31_2,c31_3,c31_4,c31_5,c31_6,c31_7,c31_8,c31_9,c31_10,c31_11,c31_12,c31_13,c31_14,c31_15,c31_16,c31_17,c31_18,c31_19,c31_20,c31_21,c31_22,c31_23,c31_24,c31_25,c31_26,c31_27,c31_28,c31_29,c31_30,c31_31,c31_32,c31_33,c31_34,c31_35,c31_36,c31_37,c31_38,c31_39,c31_40,c31_41,c31_42,c31_43,c31_44,c31_45,c31_46,c31_47,c31_48,c31_49,c31_50,c31_51,c31_52,c31_53,c31_54,c31_55,c31_56,c31_57,c31_58,c31_59,c31_60,c31_61,c31_62,c31_63,c31_64,c31_65,c31_66,c31_67,c31_68,c31_69,c31_70,c31_71,c31_72,c31_73,c31_74,c31_75,c31_76,c31_77,Bool.and_true]
    decide
  exact (chain_sum h).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma rank_31_b : Nat.primeCounting 2545 = 372 :=
  prime_count_of_score (by decide) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma rank_31_r : Nat.primeCounting 128458 = 12026 :=
  prime_count_of_score (by decide) (by decide +kernel)
theorem correction_31 : OrdinaryPrimeCount.semiprimeCorrection 16501714563 2545 128458 = 453427458 := by
  rw [correction_queries (by decide) (by decide),positive_31,rank_31_r,rank_31_b]
  decide
end OrdinaryCorrection
end

section
namespace A247603Certificate
open OrdinaryDirect OrdinaryPrimeCount

private def pieces32 : List Piece := [
  ([421, 419, 409, 401, 397, 389, 383, 379, 373, 367, 359, 353], 1475),
  ([349, 347, 337, 331, 317, 313, 311, 307, 293, 283, 281, 277], 12340),
  ([271, 269, 263, 257, 251, 241, 239, 233, 229, 227, 223, 211], 40423),
  ([199, 197, 193, 191, 181, 179, 173, 167, 163, 157, 151, 149], 103656),
  ([139, 137, 131, 127, 113, 109, 107, 103, 101, 97, 89, 83], 250588),
  ([79, 73, 71, 67, 61, 59, 53, 47, 43, 41, 37, 31], 82831),
  ([29, 23, 19], 0)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
def easy_32 : easyTotal 74938112 421 17 421 = 491313 := by
  apply total_pieces (by decide) (by decide) pieces32 (by decide +kernel) _ (by decide)
  intro i
  fin_cases i <;> decide +kernel

end A247603Certificate
end

section
namespace OrdinaryHardProof
open OrdinaryPrimeCount OrdinaryHardData
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h32_89 : hardRow 74938112 421 421 89 = 3089 :=
  row_cert (qs:=qs32_89) (cs:=trace32_89) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h32_83 : hardRow 74938112 421 421 83 = 9365 :=
  row_cert (qs:=qs32_83) (cs:=trace32_83) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h32_79 : hardRow 74938112 421 421 79 = 14632 :=
  row_cert (qs:=qs32_79) (cs:=trace32_79) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h32_73 : hardRow 74938112 421 421 73 = 22872 :=
  row_cert (qs:=qs32_73) (cs:=trace32_73) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h32_71 : hardRow 74938112 421 421 71 = 27678 :=
  row_cert (qs:=qs32_71) (cs:=trace32_71) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h32_67 : hardRow 74938112 421 421 67 = 36155 :=
  row_cert (qs:=qs32_67) (cs:=trace32_67) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h32_61 : hardRow 74938112 421 421 61 = 50225 :=
  row_cert (qs:=qs32_61) (cs:=trace32_61) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h32_59 : hardRow 74938112 421 421 59 = 58564 :=
  row_cert (qs:=qs32_59) (cs:=trace32_59) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h32_53 : hardRow 74938112 421 421 53 = 74698 :=
  row_cert (qs:=qs32_53) (cs:=trace32_53) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h32_47 : hardRow 74938112 421 421 47 = 90521 :=
  row_cert (qs:=qs32_47) (cs:=trace32_47) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h32_43 : hardRow 74938112 421 421 43 = 106994 :=
  row_cert (qs:=qs32_43) (cs:=trace32_43) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h32_41 : hardRow 74938112 421 421 41 = 121741 :=
  row_cert (qs:=qs32_41) (cs:=trace32_41) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h32_37 : hardRow 74938112 421 421 37 = 146679 :=
  row_cert (qs:=qs32_37) (cs:=trace32_37) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h32_31 : hardRow 74938112 421 421 31 = 191784 :=
  row_cert (qs:=qs32_31) (cs:=trace32_31) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h32_29 : hardRow 74938112 421 421 29 = 226206 :=
  row_cert (qs:=qs32_29) (cs:=trace32_29) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h32_23 : hardRow 74938112 421 421 23 = 317434 :=
  row_cert (qs:=qs32_23) (cs:=trace32_23) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h32_19 : hardRow 74938112 421 421 19 = 436535 :=
  row_cert (qs:=qs32_19) (cs:=trace32_19) (by decide) (by decide) (by decide +kernel)
end OrdinaryHardProof
end

section
namespace OrdinaryHardProof
open OrdinaryPrimeCount
def scores32 : List (ℕ × ℤ) := [(89, 3089), (83, 9365), (79, 14632), (73, 22872), (71, 27678), (67, 36155), (61, 50225), (59, 58564), (53, 74698), (47, 90521), (43, 106994), (41, 121741), (37, 146679), (31, 191784), (29, 226206), (23, 317434), (19, 436535)]
lemma scored32 : Scored 74938112 421 421 scores32 :=
  ⟨h32_89, ⟨h32_83, ⟨h32_79, ⟨h32_73, ⟨h32_71, ⟨h32_67, ⟨h32_61, ⟨h32_59, ⟨h32_53, ⟨h32_47, ⟨h32_43, ⟨h32_41, ⟨h32_37, ⟨h32_31, ⟨h32_29, ⟨h32_23, ⟨h32_19, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def hard32 : hardTotal 74938112 421 17 421 = 1935172 :=
  hard_from_scores_fourth (r:=93) (xs:=scores32) (by decide) (by decide) (by decide) scored32
    (by decide +kernel) (by decide +kernel)
end OrdinaryHardProof
end

section
namespace OrdinaryCorrection
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def c32_0 : chunkCheck 74938112 421 1759 0 1518572 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def c32_1 : chunkCheck 74938112 1759 3313 0 634030 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def c32_2 : chunkCheck 74938112 3313 4931 0 406366 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def c32_3 : chunkCheck 74938112 4931 6571 0 299463 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def c32_4 : chunkCheck 74938112 6571 8297 0 238257 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def c32_5 : chunkCheck 74938112 8297 8656 0 38466 = true := by decide +kernel
def rows32 : List Chunk := [
  ⟨1759,0,1518572⟩,
  ⟨3313,0,634030⟩,
  ⟨4931,0,406366⟩,
  ⟨6571,0,299463⟩,
  ⟨8297,0,238257⟩,
  ⟨8656,0,38466⟩]
lemma positive_32 : ((positiveQueries 74938112 421 8656).map (fun v => (Nat.primeCounting v : ℤ))).sum = 3135154 := by
  have h : chainCheck 74938112 421 rows32 = true := by
    simp only [rows32,chainCheck,c32_0,c32_1,c32_2,c32_3,c32_4,c32_5,Bool.and_true]
    decide
  exact (chain_sum h).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma rank_32_b : Nat.primeCounting 421 = 82 :=
  prime_count_of_score (by decide) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma rank_32_r : Nat.primeCounting 8656 = 1077 :=
  prime_count_of_score (by decide) (by decide +kernel)
theorem correction_32 : OrdinaryPrimeCount.semiprimeCorrection 74938112 421 8656 = 2559049 := by
  rw [correction_queries (by decide) (by decide),positive_32,rank_32_r,rank_32_b]
  decide
end OrdinaryCorrection
end

section
namespace A247603Certificate
open OrdinaryDirect OrdinaryPrimeCount

private def pieces37 : List Piece := [
  ([241, 239, 233, 229, 227, 223, 211, 199, 197, 193, 191, 181], 1468),
  ([179, 173, 167, 163, 157, 151, 149, 139, 137, 131, 127, 113], 13868),
  ([109, 107, 103, 101, 97, 89, 83, 79, 73, 71, 67, 61], 61295),
  ([59, 53, 47, 43, 41, 37, 31, 29, 23, 19], 24700)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
def easy_37 : easyTotal 14466630 243 17 243 = 101331 := by
  apply total_pieces (by decide) (by decide) pieces37 (by decide +kernel) _ (by decide)
  intro i
  fin_cases i <;> decide +kernel

end A247603Certificate
end

section
namespace OrdinaryHardProof
open OrdinaryPrimeCount OrdinaryHardData
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h37_59 : hardRow 14466630 243 243 59 = 1042 :=
  row_cert (qs:=qs37_59) (cs:=trace37_59) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h37_53 : hardRow 14466630 243 243 53 = 4579 :=
  row_cert (qs:=qs37_53) (cs:=trace37_53) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h37_47 : hardRow 14466630 243 243 47 = 9406 :=
  row_cert (qs:=qs37_47) (cs:=trace37_47) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h37_43 : hardRow 14466630 243 243 43 = 13877 :=
  row_cert (qs:=qs37_43) (cs:=trace37_43) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h37_41 : hardRow 14466630 243 243 41 = 17146 :=
  row_cert (qs:=qs37_41) (cs:=trace37_41) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h37_37 : hardRow 14466630 243 243 37 = 22813 :=
  row_cert (qs:=qs37_37) (cs:=trace37_37) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h37_31 : hardRow 14466630 243 243 31 = 30217 :=
  row_cert (qs:=qs37_31) (cs:=trace37_31) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h37_29 : hardRow 14466630 243 243 29 = 36207 :=
  row_cert (qs:=qs37_29) (cs:=trace37_29) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h37_23 : hardRow 14466630 243 243 23 = 51648 :=
  row_cert (qs:=qs37_23) (cs:=trace37_23) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h37_19 : hardRow 14466630 243 243 19 = 72059 :=
  row_cert (qs:=qs37_19) (cs:=trace37_19) (by decide) (by decide) (by decide +kernel)
end OrdinaryHardProof
end

section
namespace OrdinaryHardProof
open OrdinaryPrimeCount
def scores37 : List (ℕ × ℤ) := [(59, 1042), (53, 4579), (47, 9406), (43, 13877), (41, 17146), (37, 22813), (31, 30217), (29, 36207), (23, 51648), (19, 72059)]
lemma scored37 : Scored 14466630 243 243 scores37 :=
  ⟨h37_59, ⟨h37_53, ⟨h37_47, ⟨h37_43, ⟨h37_41, ⟨h37_37, ⟨h37_31, ⟨h37_29, ⟨h37_23, ⟨h37_19, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def hard37 : hardTotal 14466630 243 17 243 = 258994 :=
  hard_from_scores_fourth (r:=61) (xs:=scores37) (by decide) (by decide) (by decide) scored37
    (by decide +kernel) (by decide +kernel)
end OrdinaryHardProof
end

section
namespace OrdinaryCorrection
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def c37_0 : chunkCheck 14466630 243 1553 0 450272 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def c37_1 : chunkCheck 14466630 1553 3049 0 161991 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def c37_2 : chunkCheck 14466630 3049 3803 0 53152 = true := by decide +kernel
def rows37 : List Chunk := [
  ⟨1553,0,450272⟩,
  ⟨3049,0,161991⟩,
  ⟨3803,0,53152⟩]
lemma positive_37 : ((positiveQueries 14466630 243 3803).map (fun v => (Nat.primeCounting v : ℤ))).sum = 665415 := by
  have h : chainCheck 14466630 243 rows37 = true := by
    simp only [rows37,chainCheck,c37_0,c37_1,c37_2,Bool.and_true]
    decide
  exact (chain_sum h).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma rank_37_b : Nat.primeCounting 243 = 53 :=
  prime_count_of_score (by decide) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma rank_37_r : Nat.primeCounting 3803 = 529 :=
  prime_count_of_score (by decide) (by decide +kernel)
theorem correction_37 : OrdinaryPrimeCount.semiprimeCorrection 14466630 243 3803 = 527137 := by
  rw [correction_queries (by decide) (by decide),positive_37,rank_37_r,rank_37_b]
  decide
end OrdinaryCorrection
end

section
namespace A247603Certificate
open OrdinaryDirect OrdinaryPrimeCount

private def pieces40 : List Piece := [
  ([373, 367, 359, 353, 349, 347, 337, 331, 317, 313, 311, 307], 1649),
  ([293, 283, 281, 277, 271, 269, 263, 257, 251, 241, 239, 233], 13512),
  ([229, 227, 223, 211, 199, 197, 193, 191, 181, 179, 173, 167], 45140),
  ([163, 157, 151, 149, 139, 137, 131, 127, 113, 109, 107, 103], 124736),
  ([101, 97, 89, 83, 79, 73, 71, 67, 61, 59, 53, 47], 165134),
  ([43, 41, 37, 31, 29, 23, 19], 0)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
def easy_40 : easyTotal 53273600 376 17 376 = 350171 := by
  apply total_pieces (by decide) (by decide) pieces40 (by decide +kernel) _ (by decide)
  intro i
  fin_cases i <;> decide +kernel

end A247603Certificate
end

section
namespace OrdinaryHardProof
open OrdinaryPrimeCount OrdinaryHardData
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h40_83 : hardRow 53273600 376 376 83 = 901 :=
  row_cert (qs:=qs40_83) (cs:=trace40_83) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h40_79 : hardRow 53273600 376 376 79 = 5301 :=
  row_cert (qs:=qs40_79) (cs:=trace40_79) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h40_73 : hardRow 53273600 376 376 73 = 10033 :=
  row_cert (qs:=qs40_73) (cs:=trace40_73) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h40_71 : hardRow 53273600 376 376 71 = 13103 :=
  row_cert (qs:=qs40_71) (cs:=trace40_71) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h40_67 : hardRow 53273600 376 376 67 = 19373 :=
  row_cert (qs:=qs40_67) (cs:=trace40_67) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h40_61 : hardRow 53273600 376 376 61 = 29540 :=
  row_cert (qs:=qs40_61) (cs:=trace40_61) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h40_59 : hardRow 53273600 376 376 59 = 34932 :=
  row_cert (qs:=qs40_59) (cs:=trace40_59) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h40_53 : hardRow 53273600 376 376 53 = 49267 :=
  row_cert (qs:=qs40_53) (cs:=trace40_53) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h40_47 : hardRow 53273600 376 376 47 = 61052 :=
  row_cert (qs:=qs40_47) (cs:=trace40_47) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h40_43 : hardRow 53273600 376 376 43 = 72319 :=
  row_cert (qs:=qs40_43) (cs:=trace40_43) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h40_41 : hardRow 53273600 376 376 41 = 82488 :=
  row_cert (qs:=qs40_41) (cs:=trace40_41) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h40_37 : hardRow 53273600 376 376 37 = 99676 :=
  row_cert (qs:=qs40_37) (cs:=trace40_37) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h40_31 : hardRow 53273600 376 376 31 = 130759 :=
  row_cert (qs:=qs40_31) (cs:=trace40_31) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h40_29 : hardRow 53273600 376 376 29 = 154724 :=
  row_cert (qs:=qs40_29) (cs:=trace40_29) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h40_23 : hardRow 53273600 376 376 23 = 217732 :=
  row_cert (qs:=qs40_23) (cs:=trace40_23) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h40_19 : hardRow 53273600 376 376 19 = 300171 :=
  row_cert (qs:=qs40_19) (cs:=trace40_19) (by decide) (by decide) (by decide +kernel)
end OrdinaryHardProof
end

section
namespace OrdinaryHardProof
open OrdinaryPrimeCount
def scores40 : List (ℕ × ℤ) := [(83, 901), (79, 5301), (73, 10033), (71, 13103), (67, 19373), (61, 29540), (59, 34932), (53, 49267), (47, 61052), (43, 72319), (41, 82488), (37, 99676), (31, 130759), (29, 154724), (23, 217732), (19, 300171)]
lemma scored40 : Scored 53273600 376 376 scores40 :=
  ⟨h40_83, ⟨h40_79, ⟨h40_73, ⟨h40_71, ⟨h40_67, ⟨h40_61, ⟨h40_59, ⟨h40_53, ⟨h40_47, ⟨h40_43, ⟨h40_41, ⟨h40_37, ⟨h40_31, ⟨h40_29, ⟨h40_23, ⟨h40_19, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def hard40 : hardTotal 53273600 376 17 376 = 1281371 :=
  hard_from_scores_fourth (r:=85) (xs:=scores40) (by decide) (by decide) (by decide) scored40
    (by decide +kernel) (by decide +kernel)
end OrdinaryHardProof
end

section
namespace OrdinaryCorrection
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def c40_0 : chunkCheck 53273600 376 1699 0 1189492 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def c40_1 : chunkCheck 53273600 1699 3251 0 479164 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def c40_2 : chunkCheck 53273600 3251 4831 0 304751 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def c40_3 : chunkCheck 53273600 4831 6491 0 224384 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def c40_4 : chunkCheck 53273600 6491 7298 0 86093 = true := by decide +kernel
def rows40 : List Chunk := [
  ⟨1699,0,1189492⟩,
  ⟨3251,0,479164⟩,
  ⟨4831,0,304751⟩,
  ⟨6491,0,224384⟩,
  ⟨7298,0,86093⟩]
lemma positive_40 : ((positiveQueries 53273600 376 7298).map (fun v => (Nat.primeCounting v : ℤ))).sum = 2283884 := by
  have h : chainCheck 53273600 376 rows40 = true := by
    simp only [rows40,chainCheck,c40_0,c40_1,c40_2,c40_3,c40_4,Bool.and_true]
    decide
  exact (chain_sum h).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma rank_40_b : Nat.primeCounting 376 = 74 :=
  prime_count_of_score (by decide) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma rank_40_r : Nat.primeCounting 7298 = 930 :=
  prime_count_of_score (by decide) (by decide +kernel)
theorem correction_40 : OrdinaryPrimeCount.semiprimeCorrection 53273600 376 7298 = 1854600 := by
  rw [correction_queries (by decide) (by decide),positive_40,rank_40_r,rank_40_b]
  decide
end OrdinaryCorrection
end

section
namespace A247603Certificate
open OrdinaryDirect OrdinaryPrimeCount

private def pieces41 : List Piece := [
  ([773, 769, 761, 757, 751, 743, 739, 733, 727, 719, 709, 701], 1487),
  ([691, 683, 677, 673, 661, 659, 653, 647, 643, 641, 631, 619], 11459),
  ([617, 613, 607, 601, 599, 593, 587, 577, 571, 569, 563, 557], 32761),
  ([547, 541, 523, 521, 509, 503, 499, 491, 487, 479, 467, 463], 72404),
  ([461, 457, 449, 443, 439, 433, 431, 421, 419, 409, 401, 397], 134259),
  ([389, 383, 379, 373, 367, 359, 353, 349, 347, 337, 331, 317], 233485),
  ([313, 311, 307, 293, 283, 281, 277, 271, 269, 263, 257, 251], 403141),
  ([241, 239, 233, 229, 227, 223, 211, 199, 197, 193, 191, 181], 696834),
  ([179, 173, 167, 163, 157, 151, 149, 139, 137, 131, 127, 113], 1093865),
  ([109, 107, 103, 101, 97, 89, 83, 79, 73, 71, 67, 61], 270262),
  ([59, 53, 47, 43, 41, 37, 31, 29, 23, 19], 0)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
def easy_41 : easyTotal 476487486 781 17 781 = 2949957 := by
  apply total_pieces (by decide) (by decide) pieces41 (by decide +kernel) _ (by decide)
  intro i
  fin_cases i <;> decide +kernel

end A247603Certificate
end

section
namespace OrdinaryHardProof
open OrdinaryPrimeCount OrdinaryHardData
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h41_139 : hardRow 476487486 781 781 139 = 14305 :=
  row_cert (qs:=qs41_139) (cs:=trace41_139) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h41_137 : hardRow 476487486 781 781 137 = 21620 :=
  row_cert (qs:=qs41_137) (cs:=trace41_137) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h41_131 : hardRow 476487486 781 781 131 = 35952 :=
  row_cert (qs:=qs41_131) (cs:=trace41_131) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h41_127 : hardRow 476487486 781 781 127 = 46004 :=
  row_cert (qs:=qs41_127) (cs:=trace41_127) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h41_113 : hardRow 476487486 781 781 113 = 83973 :=
  row_cert (qs:=qs41_113) (cs:=trace41_113) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h41_109 : hardRow 476487486 781 781 109 = 102204 :=
  row_cert (qs:=qs41_109) (cs:=trace41_109) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h41_107 : hardRow 476487486 781 781 107 = 113585 :=
  row_cert (qs:=qs41_107) (cs:=trace41_107) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h41_103 : hardRow 476487486 781 781 103 = 134535 :=
  row_cert (qs:=qs41_103) (cs:=trace41_103) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h41_101 : hardRow 476487486 781 781 101 = 150013 :=
  row_cert (qs:=qs41_101) (cs:=trace41_101) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h41_97 : hardRow 476487486 781 781 97 = 174253 :=
  row_cert (qs:=qs41_97) (cs:=trace41_97) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h41_89 : hardRow 476487486 781 781 89 = 224671 :=
  row_cert (qs:=qs41_89) (cs:=trace41_89) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h41_83 : hardRow 476487486 781 781 83 = 266379 :=
  row_cert (qs:=qs41_83) (cs:=trace41_83) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h41_79 : hardRow 476487486 781 781 79 = 292585 :=
  row_cert (qs:=qs41_79) (cs:=trace41_79) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h41_73 : hardRow 476487486 781 781 73 = 332084 :=
  row_cert (qs:=qs41_73) (cs:=trace41_73) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h41_71 : hardRow 476487486 781 781 71 = 358825 :=
  row_cert (qs:=qs41_71) (cs:=trace41_71) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h41_67 : hardRow 476487486 781 781 67 = 400132 :=
  row_cert (qs:=qs41_67) (cs:=trace41_67) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h41_61 : hardRow 476487486 781 781 61 = 463957 :=
  row_cert (qs:=qs41_61) (cs:=trace41_61) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h41_59 : hardRow 476487486 781 781 59 = 507299 :=
  row_cert (qs:=qs41_59) (cs:=trace41_59) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h41_53 : hardRow 476487486 781 781 53 = 598599 :=
  row_cert (qs:=qs41_53) (cs:=trace41_53) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h41_47 : hardRow 476487486 781 781 47 = 718754 :=
  row_cert (qs:=qs41_47) (cs:=trace41_47) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h41_43 : hardRow 476487486 781 781 43 = 839835 :=
  row_cert (qs:=qs41_43) (cs:=trace41_43) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h41_41 : hardRow 476487486 781 781 41 = 943851 :=
  row_cert (qs:=qs41_41) (cs:=trace41_41) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h41_37 : hardRow 476487486 781 781 37 = 1123469 :=
  row_cert (qs:=qs41_37) (cs:=trace41_37) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h41_31 : hardRow 476487486 781 781 31 = 1451153 :=
  row_cert (qs:=qs41_31) (cs:=trace41_31) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h41_29 : hardRow 476487486 781 781 29 = 1692968 :=
  row_cert (qs:=qs41_29) (cs:=trace41_29) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h41_23 : hardRow 476487486 781 781 23 = 2116839 :=
  row_cert (qs:=qs41_23) (cs:=trace41_23) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def h41_19 : hardRow 476487486 781 781 19 = 2458833 :=
  row_cert (qs:=qs41_19) (cs:=trace41_19) (by decide) (by decide) (by decide +kernel)
end OrdinaryHardProof
end

section
namespace OrdinaryHardProof
open OrdinaryPrimeCount
def scores41 : List (ℕ × ℤ) := [(139, 14305), (137, 21620), (131, 35952), (127, 46004), (113, 83973), (109, 102204), (107, 113585), (103, 134535), (101, 150013), (97, 174253), (89, 224671), (83, 266379), (79, 292585), (73, 332084), (71, 358825), (67, 400132), (61, 463957), (59, 507299), (53, 598599), (47, 718754), (43, 839835), (41, 943851), (37, 1123469), (31, 1451153), (29, 1692968), (23, 2116839), (19, 2458833)]
lemma scored41 : Scored 476487486 781 781 scores41 :=
  ⟨h41_139, ⟨h41_137, ⟨h41_131, ⟨h41_127, ⟨h41_113, ⟨h41_109, ⟨h41_107, ⟨h41_103, ⟨h41_101, ⟨h41_97, ⟨h41_89, ⟨h41_83, ⟨h41_79, ⟨h41_73, ⟨h41_71, ⟨h41_67, ⟨h41_61, ⟨h41_59, ⟨h41_53, ⟨h41_47, ⟨h41_43, ⟨h41_41, ⟨h41_37, ⟨h41_31, ⟨h41_29, ⟨h41_23, ⟨h41_19, True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def hard41 : hardTotal 476487486 781 17 781 = 15666677 :=
  hard_from_scores_fourth (r:=147) (xs:=scores41) (by decide) (by decide) (by decide) scored41
    (by decide +kernel) (by decide +kernel)
end OrdinaryHardProof
end

section
namespace OrdinaryCorrection
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def c41_0 : chunkCheck 476487486 781 887 2 792451 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def c41_1 : chunkCheck 476487486 887 1789 1 3890622 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def c41_2 : chunkCheck 476487486 1789 3331 0 3321853 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def c41_3 : chunkCheck 476487486 3331 4951 0 2119900 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def c41_4 : chunkCheck 476487486 4951 6607 0 1556812 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def c41_5 : chunkCheck 476487486 6607 8353 0 1230933 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def c41_6 : chunkCheck 476487486 8353 10091 0 1017804 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def c41_7 : chunkCheck 476487486 10091 11933 0 868505 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def c41_8 : chunkCheck 476487486 11933 13711 0 757076 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def c41_9 : chunkCheck 476487486 13711 15551 0 670709 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def c41_10 : chunkCheck 476487486 15551 17443 0 603617 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def c41_11 : chunkCheck 476487486 17443 19417 0 547817 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def c41_12 : chunkCheck 476487486 19417 21277 0 501788 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def c41_13 : chunkCheck 476487486 21277 21828 0 143650 = true := by decide +kernel
def rows41 : List Chunk := [
  ⟨887,2,792451⟩,
  ⟨1789,1,3890622⟩,
  ⟨3331,0,3321853⟩,
  ⟨4951,0,2119900⟩,
  ⟨6607,0,1556812⟩,
  ⟨8353,0,1230933⟩,
  ⟨10091,0,1017804⟩,
  ⟨11933,0,868505⟩,
  ⟨13711,0,757076⟩,
  ⟨15551,0,670709⟩,
  ⟨17443,0,603617⟩,
  ⟨19417,0,547817⟩,
  ⟨21277,0,501788⟩,
  ⟨21828,0,143650⟩]
lemma positive_41 : ((positiveQueries 476487486 781 21828).map (fun v => (Nat.primeCounting v : ℤ))).sum = 18023537 := by
  have h : chainCheck 476487486 781 rows41 = true := by
    simp only [rows41,chainCheck,c41_0,c41_1,c41_2,c41_3,c41_4,c41_5,c41_6,c41_7,c41_8,c41_9,c41_10,c41_11,c41_12,c41_13,Bool.and_true]
    decide
  exact (chain_sum h).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma rank_41_b : Nat.primeCounting 781 = 137 :=
  prime_count_of_score (by decide) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma rank_41_r : Nat.primeCounting 21828 = 2448 :=
  prime_count_of_score (by decide) (by decide +kernel)
theorem correction_41 : OrdinaryPrimeCount.semiprimeCorrection 476487486 781 21828 = 15037725 := by
  rw [correction_queries (by decide) (by decide),positive_41,rank_41_r,rank_41_b]
  decide
end OrdinaryCorrection
end

section
open A247603Certificate OrdinaryHardProof OrdinaryCorrection

theorem OMA.solution : OMA.R_oeis_a247603_R1.H1 :=
  finish_six
    (from_23 easy_23 hard23 correction_23)
    (from_31 easy_31 hard31 correction_31)
    (from_32 easy_32 hard32 correction_32)
    (from_37 easy_37 hard37 correction_37)
    (from_40 easy_40 hard40 correction_40)
    (from_41 easy_41 hard41 correction_41)
end
