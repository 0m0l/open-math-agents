import OMAReductions.R_oeis_a347259_R1

-- Step oeis-a347259.R1.H2: hypothesis H2 of reduction oeis-a347259.R1
-- Credit: @josephabickel
-- Reuses packed base-2^W convolution, thresholdBits, and equalLevelBits from proofs/oeis-a085264.R1.H3.lean (via LTS Wiki).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e0d977f83697fb1713cf403339b366f22c52743b/proofs/oeis-a085264.R1.H3.lean (via LTS Wiki)

namespace OMA.PackedConvolution

open Finset

def pack (base count : ℕ) (f : ℕ → ℕ) : ℕ :=
  ∑ i ∈ range count, f i * base^i

theorem pack_succ (base count : ℕ) (f : ℕ → ℕ) :
    pack base (count+1) f = f 0 + base * pack base count (fun i => f (i+1)) := by
  unfold pack
  rw [sum_range_succ', add_comm, Finset.mul_sum]
  simp only [pow_zero, mul_one, add_right_inj]
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_succ']
  ring

theorem digit_pack {base count i : ℕ} (f : ℕ → ℕ) (positive : 0 < base)
    (bound : ∀ j < count, f j < base) (hi : i < count) :
    pack base count f / base^i % base = f i := by
  induction count generalizing f i with
  | zero => omega
  | succ count ih =>
    rw [pack_succ]
    cases i with
    | zero =>
      simp only [pow_zero, Nat.div_one, Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt (bound 0 (by omega))
    | succ i =>
      have hzero : f 0 / base = 0 := Nat.div_eq_of_lt (bound 0 (by omega))
      rw [pow_succ' base i, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ positive,
        hzero, Nat.zero_add]
      exact ih (fun j => f (j+1)) (fun j hj => bound (j+1) (by omega)) (by omega)

def convolution (m n : ℕ) (f g : ℕ → ℕ) (k : ℕ) : ℕ :=
  ∑ i ∈ range m, ∑ j ∈ range n, if k = i+j then f i*g j else 0

theorem pack_mul (base m n : ℕ) (f g : ℕ → ℕ) :
    pack base m f * pack base n g = pack base (m+n) (convolution m n f g) := by
  unfold pack convolution
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  calc
    ∑ i ∈ range m, ∑ j ∈ range n, (f i*base^i)*(g j*base^j) =
        ∑ i ∈ range m, ∑ j ∈ range n, ∑ k ∈ range (m+n),
          (if k=i+j then f i*g j else 0)*base^k := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      have ht : i+j ∈ range (m+n) := by
        have := mem_range.mp hi
        have := mem_range.mp hj
        rw [mem_range]
        omega
      simp_rw [ite_mul, zero_mul]
      rw [Finset.sum_ite_eq', if_pos ht, pow_add]
      ring
    _ = ∑ i ∈ range m, ∑ k ∈ range (m+n), ∑ j ∈ range n,
        (if k=i+j then f i*g j else 0)*base^k := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = ∑ k ∈ range (m+n), ∑ i ∈ range m, ∑ j ∈ range n,
        (if k=i+j then f i*g j else 0)*base^k := Finset.sum_comm
    _ = ∑ k ∈ range (m+n),
        (∑ i ∈ range m, ∑ j ∈ range n, if k=i+j then f i*g j else 0)*base^k := by
      simp_rw [Finset.sum_mul]

theorem digit_mul {base m n k : ℕ} (f g : ℕ → ℕ) (positive : 0 < base)
    (bound : ∀ j < m+n, convolution m n f g j < base) (hi : k < m+n) :
    pack base m f * pack base n g / base^k % base = convolution m n f g k := by
  rw [pack_mul]
  exact digit_pack _ positive bound hi


private theorem convolution_right (m n k : ℕ) (f g : ℕ → ℕ) :
    convolution m n f g k =
      ∑ j ∈ range n, if j ≤ k ∧ k - j < m then f (k-j)*g j else 0 := by
  unfold convolution
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j ≤ k
  · have eq (i : ℕ) : k = i+j ↔ i = k-j := by omega
    simp_rw [eq]
    simp only [Finset.sum_ite_eq', Finset.mem_range, hj, true_and]
  · have ne (i : ℕ) : ¬ k = i+j := by omega
    simp [hj, ne]



theorem pack_add (base count : ℕ) (f g : ℕ → ℕ) :
    pack base count f + pack base count g = pack base count (fun i => f i + g i) := by
  simp only [pack, Nat.add_mul, Finset.sum_add_distrib]

theorem pack_const (base count c : ℕ) (large : 2 ≤ base) :
    pack base count (fun _ => c) = c * ((base^count-1)/(base-1)) := by
  simp only [pack, ← Finset.mul_sum, Nat.geomSum_eq large]

theorem pack_lt_pow {base count : ℕ} (f : ℕ → ℕ)
    (bound : ∀ i < count, f i < base) :
    pack base count f < base^count := by
  induction count generalizing f with
  | zero => simp [pack]
  | succ count ih =>
    rw [pack_succ]
    let rest := pack base count (fun i => f (i+1))
    have tail : rest < base^count := ih _ (fun i hi => bound _ (by omega))
    have head : f 0 < base := bound 0 (by omega)
    change f 0 + base * rest < base^(count+1)
    calc
      _ < base + base*rest := Nat.add_lt_add_right head _
      _ = base*(rest+1) := by ring
      _ ≤ base*base^count := Nat.mul_le_mul_left _ (by omega)
      _ = base^(count+1) := (pow_succ' base count).symm

theorem pack_bit_in_lane (width count : ℕ) (f : ℕ → ℕ)
    (bound : ∀ i < count, f i < 2^width) {i bit : ℕ} (hi : i < count) (hb : bit < width) :
    (pack (2^width) count f).testBit (width*i+bit) = (f i).testBit bit := by
  let word := pack (2^width) count f
  calc
    word.testBit (width*i+bit) = (word / 2^(width*i)).testBit bit := by
      simpa only [Nat.add_comm] using (Nat.testBit_div_two_pow (n := width*i) word bit).symm
    _ = ((word / (2^width)^i)%2^width).testBit bit := by
      rw [Nat.pow_mul, Nat.testBit_mod_two_pow]
      simp [hb]
    _ = (f i).testBit bit := by
      rw [show word / (2^width)^i % 2^width = f i from digit_pack f (by positivity) bound hi]

theorem pack_testBit (width count : ℕ) (f : ℕ → ℕ)
    (widthPos : 0 < width) (bound : ∀ i < count, f i < 2^width) (j : ℕ) :
    (pack (2^width) count f).testBit j =
      if j/width<count then (f (j/width)).testBit (j%width) else false := by
  have address : width*(j/width)+j%width = j := by
    simpa [Nat.add_comm] using Nat.mod_add_div j width
  by_cases inside : j/width < count
  · rw [if_pos inside]
    calc
      _ = (pack (2^width) count f).testBit (width*(j/width)+j%width) :=
        congrArg (fun b => (pack (2^width) count f).testBit b) address.symm
      _ = _ := pack_bit_in_lane width count f bound inside (Nat.mod_lt _ widthPos)
  · rw [if_neg inside]
    have pos : width*count ≤ j := (Nat.mul_le_mul_left width (Nat.le_of_not_gt inside)).trans
      (by omega)
    apply Nat.testBit_lt_two_pow
    calc
      pack (2^width) count f < (2^width)^count := pack_lt_pow _ bound
      _ = 2^(width*count) := Nat.pow_mul 2 width count |>.symm
      _ ≤ 2^j := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) pos

def repeated (width count c : ℕ) : ℕ :=
  c * ((2^((width+1)*count)-1)/(2^(width+1)-1))

theorem repeated_eq_pack (width count c : ℕ) :
    repeated width count c = pack (2^(width+1)) count (fun _ => c) := by
  unfold repeated
  rw [pack_const, Nat.pow_mul]
  exact Nat.one_lt_two_pow (by omega)

def thresholdBits (word padding guards : ℕ) : ℕ :=
  (word+padding) &&& guards

theorem thresholdBits_eq_of_padded (width count level : ℕ) (f : ℕ → ℕ)
    (padded : ∀ i < count, f i + (2^width-level) < 2^(width+1)) (levelBound : level ≤ 2^width) :
    thresholdBits (pack (2^(width+1)) count f)
      (repeated width count (2^width-level)) (repeated width count (2^width)) =
        pack (2^(width+1)) count (fun i => if level ≤ f i then 2^width else 0) := by
  have highSmall : 2^width < 2^(width+1) := by
    have p : 0 < 2^width := by positivity
    rw [pow_succ]
    omega
  have indicators (i : ℕ) (_ : i < count) :
      (if level≤f i then 2^width else 0) < 2^(width+1) := by
    split <;> omega
  rw [thresholdBits, repeated_eq_pack, repeated_eq_pack, pack_add]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and,
    pack_testBit _ _ _ (by omega) padded j,
    pack_testBit _ _ _ (by omega) (fun _ _ => highSmall) j,
    pack_testBit _ _ _ (by omega) indicators j]
  by_cases inside : j/(width+1) < count
  · simp only [if_pos inside]
    by_cases high : j%(width+1) = width
    · rw [high, Nat.testBit_two_pow_self, Bool.and_true]
      by_cases marked : level ≤ f (j/(width+1))
      · rw [if_pos marked, Nat.testBit_two_pow_self]
        exact Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (by omega) (padded _ inside)
      · rw [if_neg marked, Nat.zero_testBit]
        exact Nat.testBit_lt_two_pow (by omega)
    · have hg : (2^width).testBit (j%(width+1)) = false :=
        Nat.testBit_two_pow_of_ne (Ne.symm high)
      by_cases marked : level ≤ f (j/(width+1)) <;> simp [hg,marked]
  · simp [inside]

theorem thresholdBits_eq (width count level : ℕ) (f : ℕ → ℕ)
    (bound : ∀ i < count, f i < 2^width) (levelBound : level ≤ 2^width) :
    thresholdBits (pack (2^(width+1)) count f)
      (repeated width count (2^width-level)) (repeated width count (2^width)) =
        pack (2^(width+1)) count (fun i => if level ≤ f i then 2^width else 0) := by
  apply thresholdBits_eq_of_padded width count level f _ levelBound
  intro i hi
  have := bound i hi
  rw [pow_succ]
  omega

def equalLevelBits (width count level word : ℕ) : ℕ :=
  let guards := repeated width count (2^width)
  thresholdBits word (repeated width count (2^width-level)) guards ^^^
    thresholdBits word (repeated width count (2^width-(level+1))) guards

theorem equalLevelBits_eq (width count level : ℕ) (f : ℕ → ℕ)
    (bound : ∀ i < count, f i < 2^width) (levelBound : level < 2^width) :
    equalLevelBits width count level (pack (2^(width+1)) count f) =
      pack (2^(width+1)) count (fun i => if f i = level then 2^width else 0) := by
  have highSmall : 2^width < 2^(width+1) := by
    have p : 0 < 2^width := by positivity
    rw [pow_succ]
    omega
  unfold equalLevelBits
  dsimp only
  rw [thresholdBits_eq _ _ _ _ bound (by omega), thresholdBits_eq _ _ _ _ bound (by omega)]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor]
  have h0 (p : Prop) [Decidable p] : (if p then 2^width else 0) < 2^(width+1) := by
    split <;> omega
  rw [pack_testBit _ _ _ (by omega) (fun _ _ => h0 _) j,
    pack_testBit _ _ _ (by omega) (fun _ _ => h0 _) j,
    pack_testBit _ _ _ (by omega) (fun _ _ => h0 _) j]
  by_cases inside : j/(width+1) < count
  · simp only [if_pos inside]
    let v := f (j/(width+1))
    change ((if level≤v then 2^width else 0).testBit (j%(width+1)) ^^
      (if level+1≤v then 2^width else 0).testBit (j%(width+1))) =
      (if v=level then 2^width else 0).testBit (j%(width+1))
    by_cases h : v=level
    · simp [h]
    · by_cases hv : v<level
      · have not1 : ¬ level≤v := by omega
        have not2 : ¬ level+1≤v := by omega
        simp [h,not1,not2]
      · have yes : level≤v := by omega
        have next : level+1≤v := by omega
        simp [h,yes,next]
  · simp [inside]

theorem pack_append (base a b : ℕ) (f : ℕ → ℕ) :
    pack base (a + b) f = pack base a f + base ^ a * pack base b (fun i => f (a + i)) := by
  unfold pack
  rw [Finset.sum_range_add, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_add]
  ring

end OMA.PackedConvolution

namespace OMA.A347259H2

open Finset OMA.PackedConvolution OMA.S_oeis_a347259

private def M_lo : ℕ := 161449
private def C_hi : ℕ := 160000
private def M_hi : ℕ := 4194304
private def B : ℕ := 2 ^ 17

private def smallPrimesG : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401]

private def oddPrimesLo : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569]

private def oddPrimesHi : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897]

/-! ## Fast structural primality check for small prime tables -/

private def noDivFrom (n d : ℕ) : ℕ → Bool
  | 0 => true
  | fuel + 1 => if n < d * d then true else (n % d != 0) && noDivFrom n (d + 1) fuel

private def isPrimeFast (n : ℕ) : Bool :=
  decide (2 ≤ n) && noDivFrom n 2 n

private lemma noDivFrom_sound (n d fuel : ℕ) (h : noDivFrom n d fuel = true) :
    ∀ k : ℕ, d ≤ k → k < d + fuel → k * k ≤ n → ¬ k ∣ n := by
  induction fuel generalizing d with
  | zero => intro k h1 h2; omega
  | succ f ih =>
    unfold noDivFrom at h
    by_cases hgt : n < d * d
    · intro k hdk _ hk2
      have : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
      omega
    · rw [if_neg hgt, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      intro k hdk hklt hk2
      by_cases heq : k = d
      · subst heq
        intro hdvd
        exact h.1 (Nat.mod_eq_zero_of_dvd hdvd)
      · exact ih (d + 1) h.2 k (by omega) (by omega) hk2

private lemma noDivFrom_complete (n d fuel : ℕ) (hnd : ∀ k : ℕ, d ≤ k → k * k ≤ n → ¬ k ∣ n) :
    noDivFrom n d fuel = true := by
  induction fuel generalizing d with
  | zero => rfl
  | succ f ih =>
    unfold noDivFrom
    by_cases hgt : n < d * d
    · rw [if_pos hgt]
    · rw [if_neg hgt, Bool.and_eq_true, bne_iff_ne, ne_eq]
      refine ⟨?_, ih (d + 1) (fun k hdk hk2 => hnd k (by omega) hk2)⟩
      intro hmod
      exact hnd d (le_refl d) (by omega) (Nat.dvd_of_mod_eq_zero hmod)

private lemma isPrimeFast_iff (n : ℕ) : isPrimeFast n = true ↔ n.Prime := by
  unfold isPrimeFast
  rw [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hn2, hnd⟩
    by_contra hnp
    have hmf_prime : n.minFac.Prime := Nat.minFac_prime (by omega)
    have hmf_dvd : n.minFac ∣ n := Nat.minFac_dvd n
    have hmf_sq : n.minFac * n.minFac ≤ n := by
      have hsq := Nat.minFac_sq_le_self (by omega) hnp
      nlinarith
    have hmf_ge2 : 2 ≤ n.minFac := hmf_prime.two_le
    have hmf_lt : n.minFac < 2 + n := by
      have : n.minFac ≤ n := Nat.le_of_dvd (by omega) hmf_dvd
      omega
    exact noDivFrom_sound n 2 n hnd n.minFac hmf_ge2 hmf_lt hmf_sq hmf_dvd
  · intro hp
    refine ⟨hp.two_le, noDivFrom_complete n 2 n ?_⟩
    intro k hk2 hk2n hdvd
    rcases hp.eq_one_or_self_of_dvd k hdvd with rfl | rfl
    · omega
    · nlinarith

private def checkFilteredFrom (pred : ℕ → Bool) : ℕ → ℕ → List ℕ → Bool
  | 0, _, L => L.isEmpty
  | fuel + 1, n, L =>
    if pred n then
      match L with
      | p :: rest => (p == n) && checkFilteredFrom pred fuel (n + 1) rest
      | [] => false
    else
      checkFilteredFrom pred fuel (n + 1) L

private lemma checkFilteredFrom_spec (pred : ℕ → Bool) : ∀ (fuel n : ℕ) (L : List ℕ),
    checkFilteredFrom pred fuel n L = true →
    L.Nodup ∧ (∀ p ∈ L, n ≤ p ∧ p < n + fuel ∧ pred p = true) ∧
    (∀ p : ℕ, n ≤ p → p < n + fuel → pred p = true → p ∈ L) := by
  intro fuel
  induction fuel with
  | zero =>
    intro n L h
    unfold checkFilteredFrom at h
    cases L with
    | nil =>
      refine ⟨List.nodup_nil, fun _ hp => (List.not_mem_nil hp).elim, fun p h1 h2 _ => by omega⟩
    | cons _ _ => simp at h
  | succ f ih =>
    intro n L h
    unfold checkFilteredFrom at h
    by_cases hp : pred n = true
    · rw [if_pos hp] at h
      cases L with
      | nil => simp at h
      | cons a rest =>
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        rcases h with ⟨ha, hrest⟩
        subst a
        rcases ih (n + 1) rest hrest with ⟨hnd, hmem, hcomp⟩
        refine ⟨List.nodup_cons.mpr ⟨fun hm => by have := (hmem n hm).1; omega, hnd⟩, ?_, ?_⟩
        · intro p hpm
          rcases List.mem_cons.mp hpm with rfl | htail
          · exact ⟨le_refl p, by omega, hp⟩
          · rcases hmem p htail with ⟨h1, h2, h3⟩
            exact ⟨by omega, by omega, h3⟩
        · intro p h1 h2 h3
          by_cases hpn : p = n
          · subst hpn; exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (hcomp p (by omega) (by omega) h3)
    · rw [if_neg hp] at h
      rcases ih (n + 1) L h with ⟨hnd, hmem, hcomp⟩
      refine ⟨hnd, ?_, ?_⟩
      · intro p hpm
        rcases hmem p hpm with ⟨h1, h2, h3⟩
        exact ⟨by omega, by omega, h3⟩
      · intro p h1 h2 h3
        by_cases hpn : p = n
        · subst hpn; exact (hp h3).elim
        · exact hcomp p (by omega) (by omega) h3

private lemma smallPrimesG_spec :
    smallPrimesG.Nodup ∧ (∀ p ∈ smallPrimesG, p.Prime ∧ p ≤ 401) ∧
    (∀ p : ℕ, p ≤ 401 → p.Prime → p ∈ smallPrimesG) := by
  have h : checkFilteredFrom isPrimeFast 402 0 smallPrimesG = true := by decide +kernel
  rcases checkFilteredFrom_spec isPrimeFast 402 0 smallPrimesG h with ⟨hnd, hmem, hcomp⟩
  refine ⟨hnd, ?_, ?_⟩
  · intro p hp
    rcases hmem p hp with ⟨_, hlt, hpf⟩
    exact ⟨(isPrimeFast_iff p).mp hpf, by omega⟩
  · intro p hle hpp
    exact hcomp p (Nat.zero_le p) (by omega) ((isPrimeFast_iff p).mpr hpp)

private def isOddPrimeFast (n : ℕ) : Bool :=
  isPrimeFast n && (n % 2 == 1)

private lemma isOddPrimeFast_iff (n : ℕ) : isOddPrimeFast n = true ↔ n.Prime ∧ Odd n := by
  unfold isOddPrimeFast
  rw [Bool.and_eq_true, beq_iff_eq, isPrimeFast_iff, Nat.odd_iff]

private lemma oddPrimesLo_spec :
    oddPrimesLo.Nodup ∧ (∀ p ∈ oddPrimesLo, p.Prime ∧ Odd p ∧ p ≤ 569) ∧
    (∀ p : ℕ, p ≤ 569 → p.Prime → Odd p → p ∈ oddPrimesLo) := by
  have h : checkFilteredFrom isOddPrimeFast 570 0 oddPrimesLo = true := by decide +kernel
  rcases checkFilteredFrom_spec isOddPrimeFast 570 0 oddPrimesLo h with ⟨hnd, hmem, hcomp⟩
  refine ⟨hnd, ?_, ?_⟩
  · intro p hp
    rcases hmem p hp with ⟨_, hlt, hpf⟩
    rcases (isOddPrimeFast_iff p).mp hpf with ⟨hpp, hodd⟩
    exact ⟨hpp, hodd, by omega⟩
  · intro p hle hpp hodd
    exact hcomp p (Nat.zero_le p) (by omega) ((isOddPrimeFast_iff p).mpr ⟨hpp, hodd⟩)

set_option maxHeartbeats 8000000 in
private lemma oddPrimesHi_spec :
    oddPrimesHi.Nodup ∧ (∀ p ∈ oddPrimesHi, p.Prime ∧ Odd p ∧ p ≤ 2897) ∧
    (∀ p : ℕ, p ≤ 2897 → p.Prime → Odd p → p ∈ oddPrimesHi) := by
  have h : checkFilteredFrom isOddPrimeFast 2898 0 oddPrimesHi = true := by decide +kernel
  rcases checkFilteredFrom_spec isOddPrimeFast 2898 0 oddPrimesHi h with ⟨hnd, hmem, hcomp⟩
  refine ⟨hnd, ?_, ?_⟩
  · intro p hp
    rcases hmem p hp with ⟨_, hlt, hpf⟩
    rcases (isOddPrimeFast_iff p).mp hpf with ⟨hpp, hodd⟩
    exact ⟨hpp, hodd, by omega⟩
  · intro p hle hpp hodd
    exact hcomp p (Nat.zero_le p) (by omega) ((isOddPrimeFast_iff p).mpr ⟨hpp, hodd⟩)

/-! ## Generic `pack` helpers & 1-bit AP sieve + SWAR bit-spreading -/

private lemma pack_congr {base count : ℕ} {f g : ℕ → ℕ} (h : ∀ j < count, f j = g j) :
    pack base count f = pack base count g := by
  unfold pack
  apply Finset.sum_congr rfl
  intro j hj
  rw [h j (Finset.mem_range.mp hj)]

private lemma pack_mul_const (base count c : ℕ) (f : ℕ → ℕ) :
    c * pack base count f = pack base count (fun j => c * f j) := by
  unfold pack
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

private lemma pack_pad (base a b : ℕ) (hab : a ≤ b) (f : ℕ → ℕ) :
    pack base a f = pack base b (fun i => if i < a then f i else 0) := by
  unfold pack
  have hsub : Finset.range a ⊆ Finset.range b := Finset.range_mono hab
  rw [← Finset.sum_subset hsub]
  · apply Finset.sum_congr rfl
    intro i hi
    dsimp only
    rw [if_pos (Finset.mem_range.mp hi)]
  · intro i _ hnot
    have hge : ¬ i < a := fun h => hnot (Finset.mem_range.mpr h)
    dsimp only
    rw [if_neg hge, zero_mul]

private lemma pack_slice {base len a b : ℕ} (hb : 0 < base) (hab : a + b ≤ len)
    (f : ℕ → ℕ) (hf : ∀ i < len, f i < base) :
    (pack base len f / base ^ a) % base ^ b = pack base b (fun i => f (a + i)) := by
  have hlen : len = (a + b) + (len - (a + b)) := (Nat.add_sub_of_le hab).symm
  rw [hlen, pack_append base (a + b), pack_append base a b]
  have h1 : pack base a f < base ^ a := pack_lt_pow f (fun i hi => hf i (by omega))
  have h2 : pack base b (fun i => f (a + i)) < base ^ b :=
    pack_lt_pow _ (fun i hi => hf (a + i) (by omega))
  have hpow : base ^ (a + b) = base ^ a * base ^ b := pow_add base a b
  have hmul : pack base a f + base ^ a * pack base b (fun i => f (a + i)) +
      base ^ (a + b) * pack base (len - (a + b)) (fun i => f (a + b + i)) =
      pack base a f + base ^ a * (pack base b (fun i => f (a + i)) +
        base ^ b * pack base (len - (a + b)) (fun i => f (a + b + i))) := by
    rw [hpow]; ring
  rw [hmul, Nat.add_mul_div_left _ _ (pow_pos hb a), Nat.div_eq_of_lt h1, Nat.zero_add,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h2]

private lemma pack_mod_prefix {base len m : ℕ} (hb : 0 < base) (hm : m ≤ len)
    (f : ℕ → ℕ) (hf : ∀ i < len, f i < base) :
    pack base len f % base ^ m = pack base m f := by
  have h := pack_slice hb (a := 0) (b := m) (by omega) f hf
  simpa using h

private lemma shl_one_eq_pow_lane (lane n : ℕ) : (1 <<< (lane * n)) = (2 ^ lane) ^ n := by
  rw [Nat.shiftLeft_eq, one_mul, ← Nat.pow_mul]

private lemma equalLevel_div_eq_width (w m level : ℕ) (f : ℕ → ℕ)
    (bound : ∀ i < m, f i < 2 ^ w) (hl : level < 2 ^ w) :
    equalLevelBits w m level (pack (2 ^ (w + 1)) m f) / 2 ^ w =
      pack (2 ^ (w + 1)) m (fun i => if f i = level then 1 else 0) := by
  rw [equalLevelBits_eq w m level f bound hl]
  have hmul : pack (2 ^ (w + 1)) m (fun i => if f i = level then 2 ^ w else 0) =
      2 ^ w * pack (2 ^ (w + 1)) m (fun i => if f i = level then 1 else 0) := by
    rw [pack_mul_const]
    exact pack_congr (fun i _ => by split <;> ring)
  rw [hmul, Nat.mul_div_cancel_left _ (by positivity)]

private lemma pack2_testBit (m : ℕ) (f : ℕ → ℕ) (hf : ∀ j < m, f j ≤ 1) (i : ℕ) :
    (pack 2 m f).testBit i = decide (i < m ∧ f i = 1) := by
  by_cases hi : i < m
  · have hdig := digit_pack f (by decide : 0 < 2) (fun j hj => by have := hf j hj; omega) hi
    rw [Nat.testBit_eq_decide_div_mod_eq, hdig]
    simp [hi]
  · have hlt : pack 2 m f < 2 ^ m := pack_lt_pow f (fun j hj => by have := hf j hj; omega)
    have hge : 2 ^ m ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
    have hdiv0 : pack 2 m f / 2 ^ i = 0 := Nat.div_eq_of_lt (lt_of_lt_of_le hlt hge)
    rw [Nat.testBit_eq_decide_div_mod_eq, hdiv0]
    simp [hi]

private lemma pack_pow2_testBit (W count : ℕ) (hW : 1 ≤ W) (f : ℕ → ℕ)
    (hf : ∀ j < count, f j < 2 ^ W) (b : ℕ) :
    (pack (2 ^ W) count f).testBit b = (decide (b / W < count) && (f (b / W)).testBit (b % W)) := by
  have hWpos : 0 < W := by omega
  have hdiv_lt : b % W < W := Nat.mod_lt b hWpos
  have hb_eq : W * (b / W) + b % W = b := Nat.div_add_mod b W
  by_cases hq : b / W < count
  · have hdig := digit_pack f (by positivity : 0 < 2 ^ W) hf hq
    have hbit : (pack (2 ^ W) count f / (2 ^ W) ^ (b / W) % 2 ^ W).testBit (b % W) =
        (f (b / W)).testBit (b % W) := by rw [hdig]
    rw [Nat.testBit_mod_two_pow, decide_eq_true hdiv_lt, Bool.true_and, ← Nat.pow_mul, Nat.testBit_div_two_pow, Nat.add_comm, hb_eq] at hbit
    simp [hq, hbit]
  · have hlt : pack (2 ^ W) count f < (2 ^ W) ^ count := pack_lt_pow f hf
    have hpow : (2 ^ W) ^ count = 2 ^ (W * count) := (Nat.pow_mul 2 W count).symm
    have hle : W * count ≤ b := by
      have h1 : count ≤ b / W := by omega
      have h2 : W * count ≤ W * (b / W) := Nat.mul_le_mul_left W h1
      omega
    have hge : 2 ^ (W * count) ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) hle
    have hdiv0 : pack (2 ^ W) count f / 2 ^ b = 0 := Nat.div_eq_of_lt (lt_of_lt_of_le (hpow ▸ hlt) hge)
    rw [Nat.testBit_eq_decide_div_mod_eq, hdiv0]
    simp [hq]

private def apPack1 (m start step : ℕ) : ℕ :=
  if start < m then
    let c := (m - 1 - start) / step + 1
    if c = 1 then 1 <<< start
    else (((1 <<< (step * c)) - 1) / ((1 <<< step) - 1)) <<< start
  else 0

private lemma apPack1_eq_pack {m start step : ℕ} (hs : 1 ≤ step) :
    apPack1 m start step = pack 2 m (fun j => if start ≤ j ∧ step ∣ (j - start) then 1 else 0) := by
  unfold apPack1
  by_cases hlt : start < m
  · rw [if_pos hlt]
    dsimp only
    set c := (m - 1 - start) / step + 1
    have h2s : 2 ≤ 2 ^ step := by
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ step := Nat.pow_le_pow_right (by decide) hs
    have hgeom : (if c = 1 then 1 <<< start
        else (((1 <<< (step * c)) - 1) / ((1 <<< step) - 1)) <<< start) =
        ((2 ^ (step * c) - 1) / (2 ^ step - 1)) * 2 ^ start := by
      by_cases hc1 : c = 1
      · rw [if_pos hc1, Nat.shiftLeft_eq, one_mul, hc1, mul_one]
        have hpos : 0 < 2 ^ step - 1 := by omega
        rw [Nat.div_self hpos, one_mul]
      · rw [if_neg hc1, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul, one_mul]
    rw [hgeom, Nat.pow_mul, ← Nat.geomSum_eq h2s, Finset.sum_mul]
    unfold pack
    simp_rw [ite_mul, one_mul, zero_mul]
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun t _ => start + t * step) ?hi ?hinj ?hsurj ?hval
    · intro t ht
      rw [Finset.mem_range] at ht
      have htle : t ≤ (m - 1 - start) / step := by omega
      have hmul : t * step ≤ m - 1 - start :=
        le_trans (Nat.mul_le_mul_right step htle) (Nat.div_mul_le_self _ _)
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, ⟨t, ?_⟩⟩
      rw [Nat.add_sub_cancel_left, Nat.mul_comm]
    · intro t1 _ t2 _ heq
      exact Nat.eq_of_mul_eq_mul_right (by omega) (by omega : t1 * step = t2 * step)
    · intro j hj
      rcases Finset.mem_filter.mp hj with ⟨hjr, hge, ⟨t, ht⟩⟩
      rw [Finset.mem_range] at hjr
      refine ⟨t, Finset.mem_range.mpr ?_, ?_⟩
      · have htmul : t * step ≤ m - 1 - start := by rw [Nat.mul_comm]; omega
        have htdiv : t ≤ (m - 1 - start) / step := (Nat.le_div_iff_mul_le (by omega)).mpr htmul
        omega
      · rw [Nat.mul_comm]; omega
    · intro t _
      rw [← Nat.pow_mul, ← pow_add]
      congr 1; ring
  · rw [if_neg hlt]
    unfold pack
    symm
    apply Finset.sum_eq_zero
    intro j hj
    rw [Finset.mem_range] at hj
    have : ¬ (start ≤ j ∧ step ∣ (j - start)) := by omega
    simp [this]

private lemma apPack1_testBit {m start step i : ℕ} (hs : 1 ≤ step) :
    (apPack1 m start step).testBit i = decide (i < m ∧ start ≤ i ∧ step ∣ (i - start)) := by
  rw [apPack1_eq_pack hs, pack2_testBit m _ (fun j _ => by split <;> omega)]
  by_cases h1 : i < m <;> by_cases h2 : start ≤ i ∧ step ∣ (i - start) <;> simp [h1, h2]

private def firstOffset (s0 start step : ℕ) : ℕ :=
  if s0 ≤ start then start - s0
  else
    let r := (s0 - start) % step
    if r = 0 then 0 else step - r

private lemma firstOffset_iff {s0 start step i : ℕ} (hs : 1 ≤ step) :
    (start ≤ s0 + i ∧ step ∣ (s0 + i - start)) ↔
      (firstOffset s0 start step ≤ i ∧ step ∣ (i - firstOffset s0 start step)) := by
  unfold firstOffset
  by_cases hle : s0 ≤ start
  · rw [if_pos hle]
    have hsub : s0 + i - start = i - (start - s0) := by omega
    rw [hsub]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩
  · rw [if_neg hle]
    dsimp only
    set r := (s0 - start) % step
    set q := (s0 - start) / step
    have hdiv : step * q + r = s0 - start := Nat.div_add_mod (s0 - start) step
    have hr_lt : r < step := Nat.mod_lt _ (by omega)
    have hsub : s0 + i - start = (s0 - start) + i := by omega
    rw [hsub]
    by_cases hr0 : r = 0
    · rw [if_pos hr0]
      have hd : step ∣ (s0 - start) := ⟨q, by omega⟩
      simp only [Nat.zero_le, Nat.sub_zero, true_and]
      constructor
      · rintro ⟨_, h⟩; exact (Nat.dvd_add_right hd).mp h
      · intro h; exact ⟨by omega, dvd_add hd h⟩
    · rw [if_neg hr0]
      constructor
      · rintro ⟨_, ⟨t, ht⟩⟩
        have hstep : step * t = step * q + (r + i) := by omega
        have hqt : q < t := by
          by_contra hle_qt
          have : step * t ≤ step * q := Nat.mul_le_mul_left step (by omega)
          omega
        have hri : r + i = step * (t - q) := by
          have : step * (t - q) = step * t - step * q := Nat.mul_sub_left_distrib step t q
          omega
        have hge_s : step ≤ r + i := by
          calc step = step * 1 := (mul_one step).symm
            _ ≤ step * (t - q) := Nat.mul_le_mul_left step (by omega)
            _ = r + i := hri.symm
        refine ⟨by omega, ⟨t - q - 1, ?_⟩⟩
        have hmul : step * (t - q - 1) + step = step * (t - q) := by
          have : t - q = (t - q - 1) + 1 := by omega
          conv_rhs => rw [this, mul_add, mul_one]
        omega
      · rintro ⟨hi, ⟨t, ht⟩⟩
        refine ⟨by omega, ⟨q + 1 + t, ?_⟩⟩
        have : step * (q + 1 + t) = step * q + step + step * t := by ring
        omega

private def sieve1 (m s0 : ℕ) (L : List (ℕ × ℕ)) : ℕ × ℕ :=
  L.foldl (fun (acc : ℕ × ℕ) x =>
    let off := firstOffset s0 x.1 x.2
    if off < m then
      let mask := apPack1 m off x.2
      (acc.1 ||| mask, acc.2 ||| (acc.1 &&& mask))
    else acc) (0, 0)

private lemma sieve1_testBit (m s0 : ℕ) (L : List (ℕ × ℕ)) (hs : ∀ x ∈ L, 1 ≤ x.2) (i : ℕ) :
    let c := (L.filter fun x => decide (x.1 ≤ s0 + i ∧ x.2 ∣ (s0 + i - x.1))).length
    (sieve1 m s0 L).1.testBit i = decide (i < m ∧ 1 ≤ c) ∧
    (sieve1 m s0 L).2.testBit i = decide (i < m ∧ 2 ≤ c) := by
  have hgen : ∀ (L : List (ℕ × ℕ)) (a1 a2 init : ℕ),
      (∀ x ∈ L, 1 ≤ x.2) →
      a1.testBit i = decide (i < m ∧ 1 ≤ init) →
      a2.testBit i = decide (i < m ∧ 2 ≤ init) →
      let res := L.foldl (fun (acc : ℕ × ℕ) x =>
        let off := firstOffset s0 x.1 x.2
        if off < m then
          let mask := apPack1 m off x.2
          (acc.1 ||| mask, acc.2 ||| (acc.1 &&& mask))
        else acc) (a1, a2)
      let c := init + (L.filter fun x => decide (x.1 ≤ s0 + i ∧ x.2 ∣ (s0 + i - x.1))).length
      res.1.testBit i = decide (i < m ∧ 1 ≤ c) ∧
      res.2.testBit i = decide (i < m ∧ 2 ≤ c) := by
    intro L
    induction L with
    | nil =>
      intro a1 a2 init _ h1 h2
      simp only [List.foldl_nil, List.filter_nil, List.length_nil, Nat.add_zero]
      exact ⟨h1, h2⟩
    | cons x rest ih =>
      intro a1 a2 init hst h1 h2
      have hx1 : 1 ≤ x.2 := hst x (List.mem_cons_self ..)
      have hiff := firstOffset_iff (s0 := s0) (start := x.1) (step := x.2) (i := i) hx1
      simp only [List.foldl_cons, List.filter_cons]
      set off := firstOffset s0 x.1 x.2
      by_cases hoff : off < m
      · rw [if_pos hoff]
        have hmask : (apPack1 m off x.2).testBit i = decide (i < m ∧ x.1 ≤ s0 + i ∧ x.2 ∣ (s0 + i - x.1)) := by
          rw [apPack1_testBit hx1]
          simp [hiff]
        by_cases hc : x.1 ≤ s0 + i ∧ x.2 ∣ (s0 + i - x.1)
        · have h1' : (a1 ||| apPack1 m off x.2).testBit i = decide (i < m ∧ 1 ≤ init + 1) := by
            rw [Nat.testBit_lor, h1, hmask]
            by_cases hi : i < m <;> simp [hi, hc]
          have h2' : (a2 ||| (a1 &&& apPack1 m off x.2)).testBit i = decide (i < m ∧ 2 ≤ init + 1) := by
            rw [Nat.testBit_lor, Nat.testBit_land, h1, h2, hmask]
            by_cases hi : i < m
            · by_cases hinit : init = 0
              · simp [hi, hc, hinit]
              · simp [hi, hc, show 1 ≤ init by omega, show 2 ≤ init + 1 by omega]
            · simp [hi]
          have hrec := ih _ _ (init + 1) (fun y hy => hst y (List.mem_cons_of_mem _ hy)) h1' h2'
          rw [decide_eq_true hc, if_pos rfl, List.length_cons]
          have heq : init + ((List.filter (fun x => decide (x.1 ≤ s0 + i ∧ x.2 ∣ s0 + i - x.1)) rest).length + 1) =
              init + 1 + (List.filter (fun x => decide (x.1 ≤ s0 + i ∧ x.2 ∣ s0 + i - x.1)) rest).length := by omega
          simpa only [heq] using hrec
        · have h1' : (a1 ||| apPack1 m off x.2).testBit i = decide (i < m ∧ 1 ≤ init) := by
            rw [Nat.testBit_lor, h1, hmask]
            by_cases hi : i < m <;> simp [hi, hc]
          have h2' : (a2 ||| (a1 &&& apPack1 m off x.2)).testBit i = decide (i < m ∧ 2 ≤ init) := by
            rw [Nat.testBit_lor, Nat.testBit_land, h1, h2, hmask]
            by_cases hi : i < m <;> simp [hi, hc]
          have hrec := ih _ _ init (fun y hy => hst y (List.mem_cons_of_mem _ hy)) h1' h2'
          rw [decide_eq_false hc, if_neg Bool.false_ne_true]
          exact hrec
      · rw [if_neg hoff]
        by_cases hc : x.1 ≤ s0 + i ∧ x.2 ∣ (s0 + i - x.1)
        · have hni : ¬ i < m := by
            have := (hiff.mp hc).1
            omega
          have h1' : a1.testBit i = decide (i < m ∧ 1 ≤ init + 1) := by rw [h1]; simp [hni]
          have h2' : a2.testBit i = decide (i < m ∧ 2 ≤ init + 1) := by rw [h2]; simp [hni]
          have hrec := ih a1 a2 (init + 1) (fun y hy => hst y (List.mem_cons_of_mem _ hy)) h1' h2'
          rw [decide_eq_true hc, if_pos rfl, List.length_cons]
          have heq : init + ((List.filter (fun x => decide (x.1 ≤ s0 + i ∧ x.2 ∣ s0 + i - x.1)) rest).length + 1) =
              init + 1 + (List.filter (fun x => decide (x.1 ≤ s0 + i ∧ x.2 ∣ s0 + i - x.1)) rest).length := by omega
          simpa only [heq] using hrec
        · have hrec := ih a1 a2 init (fun y hy => hst y (List.mem_cons_of_mem _ hy)) h1 h2
          rw [decide_eq_false hc, if_neg Bool.false_ne_true]
          exact hrec
  simpa [sieve1] using hgen L 0 0 0 hs (by simp) (by simp)

private def sieveOr (m : ℕ) (L : List ℕ) : ℕ :=
  L.foldl (fun acc p => acc ||| apPack1 m 0 p) 0

private lemma sieveOr_testBit (m : ℕ) (L : List ℕ) (hs : ∀ p ∈ L, 1 ≤ p) (i : ℕ) :
    (sieveOr m L).testBit i = decide (i < m ∧ ∃ p ∈ L, p ∣ i) := by
  have hgen : ∀ (L : List ℕ) (init : ℕ), (∀ p ∈ L, 1 ≤ p) →
      (L.foldl (fun acc p => acc ||| apPack1 m 0 p) init).testBit i =
        (init.testBit i || decide (i < m ∧ ∃ p ∈ L, p ∣ i)) := by
    intro L
    induction L with
    | nil => intro init _; simp
    | cons p rest ih =>
      intro init hst
      have hp1 : 1 ≤ p := hst p (List.mem_cons_self ..)
      simp only [List.foldl_cons]
      rw [ih _ (fun q hq => hst q (List.mem_cons_of_mem _ hq)), Nat.testBit_lor, apPack1_testBit hp1]
      simp only [Nat.zero_le, true_and, Nat.sub_zero, List.mem_cons, exists_eq_or_imp]
      by_cases hi : i < m <;> by_cases hd : p ∣ i <;> by_cases hex : ∃ q ∈ rest, q ∣ i <;>
        cases init.testBit i <;> simp [hi, hd, hex]
  simpa [sieveOr] using hgen L 0 hs

private def maskOfList (L : List ℕ) : ℕ :=
  L.foldl (fun acc j => acc ||| (1 <<< j)) 0

private lemma maskOfList_testBit (L : List ℕ) (i : ℕ) :
    (maskOfList L).testBit i = decide (i ∈ L) := by
  have hgen : ∀ (L : List ℕ) (init : ℕ),
      (L.foldl (fun acc j => acc ||| (1 <<< j)) init).testBit i = (init.testBit i || decide (i ∈ L)) := by
    intro L
    induction L with
    | nil => intro init; simp
    | cons a rest ih =>
      intro init
      simp only [List.foldl_cons, List.mem_cons]
      rw [ih, Nat.testBit_lor, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
      by_cases hia : i = a
      · subst hia; simp
      · by_cases hmem : i ∈ rest <;> cases init.testBit i <;> simp [hia, Ne.symm hia, hmem]
  simpa [maskOfList] using hgen L 0

/-! ## Log-depth SWAR bit-spreading (1-bit mask → 17-bit packed word) -/

private def swarLoMask (d k : ℕ) : ℕ :=
  (((1 <<< (17 * (1 <<< d))) - 1) / ((1 <<< (17 * (1 <<< (k + 1)))) - 1)) * ((1 <<< (1 <<< k)) - 1)

private def swarMasks (d : ℕ) : ℕ → List (ℕ × ℕ × ℕ)
  | 0 => []
  | k + 1 =>
    let loMask := swarLoMask d k
    let hiMask := loMask <<< (1 <<< k)
    (loMask, hiMask, 16 * (1 <<< k)) :: swarMasks d k

private def swarApply (masks : List (ℕ × ℕ × ℕ)) (x : ℕ) : ℕ :=
  masks.foldl (fun v m => (v &&& m.1) ||| ((v &&& m.2.1) <<< m.2.2)) x

private def IsSwarState (d k : ℕ) (f : ℕ → Bool) (x : ℕ) : Prop :=
  ∀ b : ℕ, x.testBit b = (decide (b / (17 * 2 ^ k) < 2 ^ (d - k) ∧ b % (17 * 2 ^ k) < 2 ^ k) &&
    f (b / (17 * 2 ^ k) * 2 ^ k + b % (17 * 2 ^ k)))

private lemma swarLoMask_testBit {d k : ℕ} (hk : k < d) (b : ℕ) :
    (swarLoMask d k).testBit b =
      decide (b / (17 * 2 ^ (k + 1)) < 2 ^ (d - (k + 1)) ∧ b % (17 * 2 ^ (k + 1)) < 2 ^ k) := by
  unfold swarLoMask
  set S := 17 * 2 ^ (k + 1)
  set N := 2 ^ (d - (k + 1))
  have hSpos : 1 ≤ S := by have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by decide); omega
  have h1d : (1 <<< d) = 2 ^ d := by rw [Nat.shiftLeft_eq, one_mul]
  have h1k1 : (1 <<< (k + 1)) = 2 ^ (k + 1) := by rw [Nat.shiftLeft_eq, one_mul]
  have h1k : (1 <<< k) = 2 ^ k := by rw [Nat.shiftLeft_eq, one_mul]
  have hSN : 17 * 2 ^ d = S * N := by
    dsimp only [S, N]
    rw [mul_assoc, ← pow_add, show (k + 1) + (d - (k + 1)) = d by omega]
  have hpack : (((1 <<< (17 * (1 <<< d))) - 1) / ((1 <<< (17 * (1 <<< (k + 1)))) - 1)) * ((1 <<< (1 <<< k)) - 1) =
      pack (2 ^ S) N (fun _ => 2 ^ (2 ^ k) - 1) := by
    rw [h1d, h1k1, h1k, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul, one_mul, one_mul,
        hSN, Nat.mul_comm _ (2 ^ (2 ^ k) - 1), Nat.pow_mul]
    exact (pack_const (2 ^ S) N (2 ^ (2 ^ k) - 1) (by
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ S := Nat.pow_le_pow_right (by decide) hSpos)).symm
  rw [hpack]
  have hval_lt : 2 ^ (2 ^ k) - 1 < 2 ^ S := by
    have hltS : 2 ^ k < S := by
      dsimp only [S]; rw [pow_succ]; have : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by decide); omega
    have hpow : 2 ^ (2 ^ k) < 2 ^ S := Nat.pow_lt_pow_right (by decide) hltS
    have hpos : 0 < 2 ^ (2 ^ k) := by positivity
    omega
  rw [pack_pow2_testBit S N hSpos (fun _ => 2 ^ (2 ^ k) - 1) (fun _ _ => hval_lt) b]
  rw [Nat.testBit_two_pow_sub_one]
  by_cases h1 : b / S < N <;> by_cases h2 : b % S < 2 ^ k <;> simp [h1, h2]

private lemma swarStep_preserves {d k : ℕ} (hk : k < d) (f : ℕ → Bool) (x : ℕ)
    (hx : IsSwarState d (k + 1) f x) :
    IsSwarState d k f ((x &&& swarLoMask d k) ||| ((x &&& (swarLoMask d k <<< (1 <<< k))) <<< (16 * (1 <<< k)))) := by
  intro b
  set K := 2 ^ k
  set S1 := 17 * K
  set S2 := 17 * 2 ^ (k + 1)
  set N2 := 2 ^ (d - (k + 1))
  set N1 := 2 ^ (d - k)
  have hKpos : 0 < K := Nat.pos_of_ne_zero (by positivity)
  have hS2 : S2 = 2 * S1 := by dsimp only [S2, S1, K]; rw [pow_succ]; ring
  have hS2_K : S2 = 34 * K := by dsimp only [S2, K]; rw [pow_succ]; ring
  have hN1 : N1 = 2 * N2 := by
    dsimp only [N1, N2]
    rw [show d - k = (d - (k + 1)) + 1 by omega, pow_succ, mul_comm]
  have h1k : (1 <<< k) = K := by rw [Nat.shiftLeft_eq, one_mul]
  set Q := b / S2
  set R := b % S2
  have hb_eq : S2 * Q + R = b := Nat.div_add_mod b S2
  have hR_lt : R < S2 := Nat.mod_lt b (by omega)
  rw [Nat.testBit_lor, Nat.testBit_land, h1k, Nat.testBit_shiftLeft, Nat.testBit_land, Nat.testBit_shiftLeft]
  rw [swarLoMask_testBit hk b, hx b]
  simp only [ge_iff_le]
  have hlhs_eq : ((decide (b / (17 * 2 ^ (k + 1)) < 2 ^ (d - (k + 1)) ∧ b % (17 * 2 ^ (k + 1)) < 2 ^ (k + 1)) &&
      f (b / (17 * 2 ^ (k + 1)) * 2 ^ (k + 1) + b % (17 * 2 ^ (k + 1)))) &&
      decide (b / (17 * 2 ^ (k + 1)) < 2 ^ (d - (k + 1)) ∧ b % (17 * 2 ^ (k + 1)) < 2 ^ k)) =
      ((decide (Q < N2 ∧ R < 2 ^ (k + 1)) && f (Q * 2 ^ (k + 1) + R)) && decide (Q < N2 ∧ R < K)) := rfl
  rw [hlhs_eq]
  have h2k1 : 2 ^ (k + 1) = 2 * K := by dsimp only [K]; rw [pow_succ, mul_comm]
  have hS2Q : S2 * Q = S1 * (2 * Q) := by rw [hS2]; ring
  have hS2Q1 : S2 * Q + S1 = S1 * (2 * Q + 1) := by rw [hS2]; ring
  have hQ_pos_of_R_lt : ∀ (hR_lt16 : R < 16 * K) (hb16 : 16 * K ≤ b), 1 ≤ Q := by
    intro hR_lt16 hb16
    rcases Nat.eq_zero_or_pos Q with hq0 | hqpos
    · exfalso; rw [hq0, mul_zero, zero_add] at hb_eq; omega
    · exact hqpos
  by_cases hR1 : R < K
  · have hdiv1 : b / S1 = 2 * Q := by
      have : b = S1 * (2 * Q) + R := by omega
      rw [this, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega : R < S1), Nat.add_zero]
    have hmod1 : b % S1 = R := by
      have : b = S1 * (2 * Q) + R := by omega
      rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : R < S1)]
    have hhi_false : (decide (16 * K ≤ b) &&
        (x.testBit (b - 16 * K) && (decide (K ≤ b - 16 * K) && (swarLoMask d k).testBit (b - 16 * K - K)))) = false := by
      by_cases hb16 : 16 * K ≤ b
      · have hQ1 : 1 ≤ Q := hQ_pos_of_R_lt (by omega) hb16
        have hsub : b - 16 * K - K = S2 * (Q - 1) + (R + 17 * K) := by
          have : S2 * Q = S2 * (Q - 1) + S2 := by
            conv_lhs => rw [show Q = (Q - 1) + 1 by omega, mul_add, mul_one]
          omega
        have hmod_sub : (b - 16 * K - K) % S2 = R + 17 * K := by
          rw [hsub, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        rw [swarLoMask_testBit hk, show (b - 16 * K - K) % (17 * 2 ^ (k + 1)) = R + 17 * K from hmod_sub]
        have hnotK : ¬ R + 17 * K < 2 ^ k := by dsimp only [K]; omega
        simp [hnotK]
      · simp [hb16]
    rw [hhi_false, Bool.or_false, show b / (17 * 2 ^ k) = 2 * Q from hdiv1, show b % (17 * 2 ^ k) = R from hmod1, h2k1]
    have hlt_iff : 2 * Q < N1 ↔ Q < N2 := by omega
    have hidx : Q * (2 * K) + R = 2 * Q * K + R := by ring
    have hR2K : R < 2 * K := by omega
    have hRK : R < 2 ^ k := hR1
    by_cases hQ : Q < N2
    · have hQ1 : 2 * Q < N1 := hlt_iff.mpr hQ
      change (decide (Q < N2 ∧ R < 2 * K) && f (Q * (2 * K) + R) && decide (Q < N2 ∧ R < K)) =
        (decide (2 * Q < N1 ∧ R < K) && f (2 * Q * K + R))
      simp [hQ, hQ1, hR1, hR2K, hidx]
    · have hQ1 : ¬ 2 * Q < N1 := fun h => hQ (hlt_iff.mp h)
      change (decide (Q < N2 ∧ R < 2 * K) && f (Q * (2 * K) + R) && decide (Q < N2 ∧ R < K)) =
        (decide (2 * Q < N1 ∧ R < K) && f (2 * Q * K + R))
      simp [hQ, hQ1]
  · by_cases hR2 : R < 17 * K
    · have hmod1 : b % S1 = R := by
        have : b = S1 * (2 * Q) + R := by omega
        rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : R < S1)]
      have hhi_false : (decide (16 * K ≤ b) &&
          (x.testBit (b - 16 * K) && (decide (K ≤ b - 16 * K) && (swarLoMask d k).testBit (b - 16 * K - K)))) = false := by
        by_cases hb16 : 16 * K ≤ b
        · by_cases hKsub : K ≤ b - 16 * K
          · have hQ1 : 1 ≤ Q := by
              rcases Nat.eq_zero_or_pos Q with hq0 | hqpos
              · exfalso; rw [hq0, mul_zero, zero_add] at hb_eq; omega
              · exact hqpos
            have hsub2 : b - 16 * K - K = S2 * (Q - 1) + (R + 17 * K) := by
              have : S2 * Q = S2 * (Q - 1) + S2 := by
                conv_lhs => rw [show Q = (Q - 1) + 1 by omega, mul_add, mul_one]
              omega
            have hmod_sub : (b - 16 * K - K) % S2 = R + 17 * K := by
              rw [hsub2, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
            rw [swarLoMask_testBit hk, show (b - 16 * K - K) % (17 * 2 ^ (k + 1)) = R + 17 * K from hmod_sub]
            have hnotK : ¬ R + 17 * K < 2 ^ k := by dsimp only [K]; omega
            simp [hnotK]
          · simp [hKsub]
        · simp [hb16]
      rw [hhi_false, Bool.or_false, show b % (17 * 2 ^ k) = R from hmod1]
      change (decide (Q < N2 ∧ R < 2 ^ (k + 1)) && f (Q * 2 ^ (k + 1) + R) && decide (Q < N2 ∧ R < K)) =
        (decide (b / S1 < N1 ∧ R < K) && f (b / S1 * K + R))
      simp [hR1]
    · by_cases hR3 : R < 18 * K
      · have hdiv1 : b / S1 = 2 * Q + 1 := by
          have : b = S1 * (2 * Q + 1) + (R - S1) := by omega
          rw [this, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega : R - S1 < S1), Nat.add_zero]
        have hmod1 : b % S1 = R - S1 := by
          have : b = S1 * (2 * Q + 1) + (R - S1) := by omega
          rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : R - S1 < S1)]
        have hb16 : 16 * K ≤ b := by omega
        have hKsub : K ≤ b - 16 * K := by omega
        have hsub1 : b - 16 * K = S2 * Q + (R - 16 * K) := by omega
        have hsub2 : b - 16 * K - K = S2 * Q + (R - 17 * K) := by omega
        have hdiv_s1 : (b - 16 * K) / S2 = Q := by
          rw [hsub1, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
        have hmod_s1 : (b - 16 * K) % S2 = R - 16 * K := by
          rw [hsub1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        have hdiv_s2 : (b - 16 * K - K) / S2 = Q := by
          rw [hsub2, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
        have hmod_s2 : (b - 16 * K - K) % S2 = R - 17 * K := by
          rw [hsub2, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        rw [hx (b - 16 * K), swarLoMask_testBit hk (b - 16 * K - K)]
        rw [show (b - 16 * K) / (17 * 2 ^ (k + 1)) = Q from hdiv_s1,
            show (b - 16 * K) % (17 * 2 ^ (k + 1)) = R - 16 * K from hmod_s1,
            show (b - 16 * K - K) / (17 * 2 ^ (k + 1)) = Q from hdiv_s2,
            show (b - 16 * K - K) % (17 * 2 ^ (k + 1)) = R - 17 * K from hmod_s2,
            show b / (17 * 2 ^ k) = 2 * Q + 1 from hdiv1,
            show b % (17 * 2 ^ k) = R - S1 from hmod1,
            h2k1]
        have hlt_iff : 2 * Q + 1 < N1 ↔ Q < N2 := by omega
        have hidx : Q * (2 * K) + (R - 16 * K) = (2 * Q + 1) * K + (R - S1) := by
          have hmul1 : Q * (2 * K) = 2 * Q * K := by ring
          have hmul2 : (2 * Q + 1) * K = 2 * Q * K + K := by ring
          dsimp only [S1]; omega
        have h1 : R - 16 * K < 2 * K := by omega
        have h2 : R - 17 * K < K := by omega
        have h3 : R - S1 < K := by dsimp only [S1]; omega
        change (decide (Q < N2 ∧ R < 2 * K) && f (Q * (2 * K) + R) && decide (Q < N2 ∧ R < K) ||
          decide (16 * K ≤ b) &&
            (decide (Q < N2 ∧ R - 16 * K < 2 * K) && f (Q * (2 * K) + (R - 16 * K)) &&
              (decide (K ≤ b - 16 * K) && decide (Q < N2 ∧ R - 17 * K < K)))) =
          (decide (2 * Q + 1 < N1 ∧ R - S1 < K) && f ((2 * Q + 1) * K + (R - S1)))
        by_cases hQ : Q < N2
        · have hQ1 : 2 * Q + 1 < N1 := hlt_iff.mpr hQ
          simp [hQ, hQ1, hR1, hb16, hKsub, h1, h2, h3, hidx]
        · have hQ1 : ¬ 2 * Q + 1 < N1 := fun h => hQ (hlt_iff.mp h)
          simp [hQ, hQ1, hR1]
      · have hmod1 : b % S1 = R - S1 := by
          have : b = S1 * (2 * Q + 1) + (R - S1) := by omega
          rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : R - S1 < S1)]
        have hsub2 : b - 16 * K - K = S2 * Q + (R - 17 * K) := by omega
        have hmod_s2 : (b - 16 * K - K) % S2 = R - 17 * K := by
          rw [hsub2, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        rw [swarLoMask_testBit hk, show (b - 16 * K - K) % (17 * 2 ^ (k + 1)) = R - 17 * K from hmod_s2,
            show b % (17 * 2 ^ k) = R - S1 from hmod1]
        have hnot1 : ¬ R - 17 * K < K := by omega
        have hnot2 : ¬ R - S1 < K := by dsimp only [S1]; omega
        change (decide (Q < N2 ∧ R < 2 ^ (k + 1)) && f (Q * 2 ^ (k + 1) + R) && decide (Q < N2 ∧ R < K) ||
          decide (16 * K ≤ b) &&
            (x.testBit (b - 16 * K) && (decide (K ≤ b - 16 * K) && decide ((b - 16 * K - K) / S2 < N2 ∧ R - 17 * K < K)))) =
          (decide (b / S1 < N1 ∧ R - S1 < K) && f (b / S1 * K + (R - S1)))
        simp [hR1, hnot1, hnot2]

private lemma swarApply_spec (d : ℕ) (f : ℕ → Bool) : ∀ (k : ℕ), k ≤ d → ∀ (x : ℕ),
    IsSwarState d k f x → IsSwarState d 0 f (swarApply (swarMasks d k) x) := by
  intro k
  induction k with
  | zero => intro _ x hx; exact hx
  | succ k ih =>
    intro hkd x hx
    unfold swarMasks swarApply
    simp only [List.foldl_cons]
    exact ih (by omega) _ (swarStep_preserves (by omega) f x hx)

private lemma swarApply_eq_pack (d : ℕ) (f : ℕ → Bool) (x : ℕ)
    (hx : ∀ i : ℕ, x.testBit i = (decide (i < 2 ^ d) && f i)) :
    swarApply (swarMasks d d) x = pack B (2 ^ d) (fun i => if f i then 1 else 0) := by
  have hinit : IsSwarState d d f x := by
    intro b
    rw [hx b, Nat.sub_self, pow_zero]
    have hpos : 0 < 17 * 2 ^ d := by positivity
    by_cases hlt : b < 2 ^ d
    · have hdiv0 : b / (17 * 2 ^ d) = 0 := Nat.div_eq_of_lt (by omega)
      have hmodb : b % (17 * 2 ^ d) = b := Nat.mod_eq_of_lt (by omega)
      simp [hlt, hdiv0, hmodb]
    · by_cases hlt17 : b < 17 * 2 ^ d
      · have hmodb : b % (17 * 2 ^ d) = b := Nat.mod_eq_of_lt hlt17
        simp [hlt, hmodb]
      · have hdiv1 : 1 ≤ b / (17 * 2 ^ d) := (Nat.le_div_iff_mul_le hpos).mpr (by omega)
        simp [hlt, show ¬ b / (17 * 2 ^ d) < 1 by omega]
  have hfin := swarApply_spec d f d (le_refl d) x hinit
  apply Nat.eq_of_testBit_eq
  intro b
  rw [hfin b, B, pack_pow2_testBit 17 (2 ^ d) (by decide) _ (fun i _ => by split <;> decide) b]
  simp only [pow_zero, mul_one, Nat.sub_zero]
  by_cases hq : b / 17 < 2 ^ d <;> by_cases hr : b % 17 < 1
  · have hr0 : b % 17 = 0 := by omega
    rw [hr0]
    cases hf : f (b / 17) <;> simp [hq]
  · have hrne : b % 17 ≠ 0 := by omega
    have h1f : (1 : ℕ).testBit (b % 17) = false := by
      have h := Nat.testBit_two_pow (n := 0) (m := b % 17)
      simpa [pow_zero, Ne.symm hrne] using h
    cases hf : f (b / 17) <;> simp [hq, hr, h1f]
  · simp [hq]
  · simp [hq]

/-! ## Number theory lemmas for `Ω(s)` and prime count bound -/

private lemma odd_dvd_iff_ap {q j : ℕ} (hq : Odd q) :
    q ∣ (2 * j + 1) ↔ (q - 1) / 2 ≤ j ∧ q ∣ (j - (q - 1) / 2) := by
  rcases hq with ⟨r, rfl⟩
  have hhalf : (2 * r + 1 - 1) / 2 = r := by omega
  rw [hhalf]
  constructor
  · intro hd
    have hjr : r ≤ j := by
      have hle := Nat.le_of_dvd (by omega) hd
      omega
    refine ⟨hjr, ?_⟩
    have hsub : 2 * (j - r) = (2 * j + 1) - (2 * r + 1) := by omega
    have hd2 : (2 * r + 1) ∣ 2 * (j - r) := by
      rw [hsub]
      exact Nat.dvd_sub hd (dvd_refl _)
    have hcop : Nat.Coprime (2 * r + 1) 2 := by
      rw [Nat.coprime_comm]
      exact Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
    exact hcop.dvd_of_dvd_mul_left hd2
  · rintro ⟨hjr, ⟨t, ht⟩⟩
    refine ⟨2 * t + 1, ?_⟩
    have hj : j = r + (2 * r + 1) * t := by omega
    calc 2 * j + 1 = 2 * (r + (2 * r + 1) * t) + 1 := by rw [hj]
      _ = (2 * r + 1) * (2 * t + 1) := by ring

private def primeAndSqPairs (primes : List ℕ) (limit : ℕ) : List (ℕ × ℕ) :=
  (primes.map fun p => ((p - 1) / 2, p)) ++
  ((primes.filter fun p => decide (p * p < limit)).map fun p => ((p * p - 1) / 2, p * p))

private lemma primeAndSqPairs_pos (primes : List ℕ) (limit : ℕ) (hpr : ∀ p ∈ primes, p.Prime ∧ Odd p) :
    ∀ x ∈ primeAndSqPairs primes limit, 1 ≤ x.2 := by
  intro x hx
  unfold primeAndSqPairs at hx
  rcases List.mem_append.mp hx with h1 | h2
  · rcases List.mem_map.mp h1 with ⟨p, hp, rfl⟩
    exact (hpr p hp).1.one_le
  · rcases List.mem_map.mp h2 with ⟨p, hp, rfl⟩
    have hpp := (hpr p (List.mem_filter.mp hp).1).1.one_le
    exact Nat.mul_le_mul hpp hpp

private lemma primeAndSqPairs_count (primes : List ℕ) (limit : ℕ)
    (hnd : primes.Nodup) (hpr : ∀ p ∈ primes, p.Prime ∧ Odd p)
    {j : ℕ} (hs : 2 * j + 1 < limit) :
    let c := ((primeAndSqPairs primes limit).filter fun x => decide (x.1 ≤ j ∧ x.2 ∣ (j - x.1))).length
    let sm := ∑ p ∈ primes.toFinset, (2 * j + 1).factorization p
    (1 ≤ c ↔ 1 ≤ sm) ∧ (c = 1 ↔ sm = 1) := by
  intro c sm
  set s := 2 * j + 1
  have hs0 : s ≠ 0 := by omega
  have hc_eq : c = ∑ p ∈ primes.toFinset, min 2 (s.factorization p) := by
    have hfilt1 : ((primes.map fun p => ((p - 1) / 2, p)).filter
        fun x => decide (x.1 ≤ j ∧ x.2 ∣ (j - x.1))).length =
        (primes.filter fun p => decide (p ∣ s)).length := by
      rw [List.filter_map, List.length_map]
      congr 1
      apply List.filter_congr
      intro p hp
      have hiff := odd_dvd_iff_ap (j := j) (hpr p hp).2
      dsimp only [s]
      by_cases h : p ∣ 2 * j + 1
      · have h' := hiff.mp h; simp [h, h'.1, h'.2]
      · have h' : ¬ ((p - 1) / 2 ≤ j ∧ p ∣ j - (p - 1) / 2) := fun hc => h (hiff.mpr hc)
        by_cases h1 : (p - 1) / 2 ≤ j <;> simp [h, h1]
        · intro h2; exact h' ⟨h1, h2⟩
    have hfilt2 : (((primes.filter fun p => decide (p * p < limit)).map fun p => ((p * p - 1) / 2, p * p)).filter
        fun x => decide (x.1 ≤ j ∧ x.2 ∣ (j - x.1))).length =
        (primes.filter fun p => decide (p * p < limit ∧ p * p ∣ s)).length := by
      rw [List.filter_map, List.length_map, List.filter_filter]
      congr 1
      apply List.filter_congr
      intro p hp
      have hodd : Odd (p * p) := (hpr p hp).2.mul (hpr p hp).2
      have hiff := odd_dvd_iff_ap (j := j) hodd
      dsimp only [s]
      by_cases h1 : p * p < limit
      · by_cases h2 : p * p ∣ 2 * j + 1
        · have h' := hiff.mp h2; simp [h1, h2, h'.1, h'.2]
        · have h' : ¬ ((p * p - 1) / 2 ≤ j ∧ p * p ∣ j - (p * p - 1) / 2) := fun hc => h2 (hiff.mpr hc)
          by_cases h3 : (p * p - 1) / 2 ≤ j <;> simp [h1, h2, h3]
          · intro h4; exact h' ⟨h3, h4⟩
      · simp [h1]
    have hc_split : c = (primes.filter fun p => decide (p ∣ s)).length +
        (primes.filter fun p => decide (p * p < limit ∧ p * p ∣ s)).length := by
      dsimp only [c, primeAndSqPairs]
      rw [List.filter_append, List.length_append, hfilt1, hfilt2]
    rw [hc_split]
    have hcard1 : (primes.filter fun p => decide (p ∣ s)).length =
        ∑ p ∈ primes.toFinset, if p ∣ s then 1 else 0 := by
      rw [← List.toFinset_card_of_nodup (hnd.filter _)]
      have hset : (primes.filter fun p => decide (p ∣ s)).toFinset = primes.toFinset.filter (fun p => p ∣ s) := by
        ext p; simp
      rw [hset, Finset.card_filter]
    have hcard2 : (primes.filter fun p => decide (p * p < limit ∧ p * p ∣ s)).length =
        ∑ p ∈ primes.toFinset, if p * p < limit ∧ p * p ∣ s then 1 else 0 := by
      rw [← List.toFinset_card_of_nodup (hnd.filter _)]
      have hset : (primes.filter fun p => decide (p * p < limit ∧ p * p ∣ s)).toFinset =
          primes.toFinset.filter (fun p => p * p < limit ∧ p * p ∣ s) := by
        ext p; simp
      rw [hset, Finset.card_filter]
    rw [hcard1, hcard2, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    have hpp := (hpr p (List.mem_toFinset.mp hp)).1
    have h1 : p ∣ s ↔ 1 ≤ s.factorization p := by
      simpa using hpp.pow_dvd_iff_le_factorization hs0 (k := 1)
    have h2 : p * p ∣ s ↔ 2 ≤ s.factorization p := by
      rw [← pow_two]
      exact hpp.pow_dvd_iff_le_factorization hs0 (k := 2)
    by_cases hv2 : 2 ≤ s.factorization p
    · have hd2 : p * p ∣ s := h2.mpr hv2
      have hd1 : p ∣ s := h1.mpr (by omega)
      have hlt2 : p * p < limit := lt_of_le_of_lt (Nat.le_of_dvd (by omega) hd2) hs
      simp [hd1, hd2, hlt2, Nat.min_eq_left hv2]
    · by_cases hv1 : 1 ≤ s.factorization p
      · have hd1 : p ∣ s := h1.mpr hv1
        have hnd2 : ¬ p * p ∣ s := fun h => hv2 (h2.mp h)
        have hfeq : s.factorization p = 1 := by omega
        simp [hd1, hnd2, hfeq]
      · have hnd1 : ¬ p ∣ s := fun h => hv1 (h1.mp h)
        have hnd2 : ¬ p * p ∣ s := fun h => hv2 (h2.mp h)
        have hfeq : s.factorization p = 0 := by omega
        simp [hnd1, hnd2, hfeq]
  rw [hc_eq]
  have hsm_def : sm = ∑ p ∈ primes.toFinset, s.factorization p := rfl
  constructor
  · have hzero : (∑ p ∈ primes.toFinset, min 2 (s.factorization p) = 0) ↔ sm = 0 := by
      rw [hsm_def, Finset.sum_eq_zero_iff, Finset.sum_eq_zero_iff]
      constructor <;> intro h p hp <;> have := h p hp <;> omega
    omega
  · constructor
    · intro h1
      have hle1 : ∀ p ∈ primes.toFinset, min 2 (s.factorization p) ≤ 1 := fun p hp =>
        h1 ▸ Finset.single_le_sum (f := fun q => min 2 (s.factorization q)) (fun _ _ => Nat.zero_le _) hp
      have heq : sm = ∑ p ∈ primes.toFinset, min 2 (s.factorization p) := by
        rw [hsm_def]
        apply Finset.sum_congr rfl
        intro p hp
        have := hle1 p hp
        omega
      omega
    · intro h1
      have hle1 : ∀ p ∈ primes.toFinset, s.factorization p ≤ 1 := fun p hp =>
        (hsm_def ▸ h1) ▸ Finset.single_le_sum (f := fun q => s.factorization q) (fun _ _ => Nat.zero_le _) hp
      have heq : ∑ p ∈ primes.toFinset, min 2 (s.factorization p) = sm := by
        rw [hsm_def]
        apply Finset.sum_congr rfl
        intro p hp
        have := hle1 p hp
        omega
      omega

private lemma cardFactors_eq_sum_factorization {s : ℕ} (hs0 : s ≠ 0) :
    ArithmeticFunction.cardFactors s = ∑ p ∈ s.primeFactors, s.factorization p := by
  have hprod : ∏ p ∈ s.primeFactors, p ^ s.factorization p = s := by
    simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hs0
  conv_lhs => rw [← hprod]
  have hne : ∀ p ∈ s.primeFactors, p ^ s.factorization p ≠ 0 := fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero
  have hcf_prod : ∀ (T : Finset ℕ) (f : ℕ → ℕ), (∀ p ∈ T, f p ≠ 0) →
      ArithmeticFunction.cardFactors (∏ p ∈ T, f p) = ∑ p ∈ T, ArithmeticFunction.cardFactors (f p) := by
    intro T f hf
    classical
    induction T using Finset.induction with
    | empty => simp
    | insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha,
          ArithmeticFunction.cardFactors_mul (hf a (Finset.mem_insert_self ..))
            (Finset.prod_ne_zero_iff.mpr (fun x hx => hf x (Finset.mem_insert_of_mem hx))),
          ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))]
  rw [hcf_prod s.primeFactors (fun p => p ^ s.factorization p) hne]
  apply Finset.sum_congr rfl
  intro p hp
  rw [ArithmeticFunction.cardFactors_pow, ArithmeticFunction.cardFactors_apply_prime (Nat.prime_of_mem_primeFactors hp), mul_one]

private lemma odd_omega_split_gen (primes : List ℕ) (bound : ℕ)
    (hmem_pr : ∀ p ∈ primes, p.Prime ∧ Odd p ∧ p ≤ bound)
    (hcomp_pr : ∀ p : ℕ, p ≤ bound → p.Prime → Odd p → p ∈ primes)
    {s : ℕ} (hodd : Odd s) (hs : s < (bound + 1) * (bound + 1)) :
    let sm := ∑ p ∈ primes.toFinset, s.factorization p
    (sm = 0 ↔ s = 1 ∨ (s.Prime ∧ bound < s)) ∧
    (sm = 1 ↔ (s ∈ primes) ∨ (ArithmeticFunction.cardFactors s = 2 ∧ ∃ q : ℕ, q.Prime ∧ bound < q ∧ q ∣ s)) := by
  intro sm
  have hs0 : s ≠ 0 := by rcases hodd with ⟨r, rfl⟩; omega
  have hcf := cardFactors_eq_sum_factorization hs0
  have hsmall_sub : s.primeFactors.filter (· ≤ bound) ⊆ primes.toFinset := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpf, hle⟩
    have hpp := Nat.prime_of_mem_primeFactors hpf
    have hpd := Nat.dvd_of_mem_primeFactors hpf
    have hpodd : Odd p := by
      rcases hodd with ⟨r, rfl⟩
      by_contra hev
      have h2 : 2 ∣ p := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hev)
      have h2s : 2 ∣ 2 * r + 1 := h2.trans hpd
      omega
    exact List.mem_toFinset.mpr (hcomp_pr p hle hpp hpodd)
  have hsm_eq : sm = ∑ p ∈ s.primeFactors.filter (· ≤ bound), s.factorization p := by
    dsimp [sm]
    symm
    apply Finset.sum_subset hsmall_sub
    intro p hp hnot
    by_cases hpf : p ∈ s.primeFactors
    · have hle := (hmem_pr p (List.mem_toFinset.mp hp)).2.2
      exact (hnot (Finset.mem_filter.mpr ⟨hpf, hle⟩)).elim
    · exact Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
  set lgSet := s.primeFactors.filter (fun p => ¬ p ≤ bound)
  have hsplit : ArithmeticFunction.cardFactors s = sm + ∑ p ∈ lgSet, s.factorization p := by
    rw [hcf, hsm_eq, ← Finset.sum_filter_add_sum_filter_not s.primeFactors (· ≤ bound)]
  have hlg_card : lgSet.card ≤ 1 := by
    by_contra h2
    have hge2 : 1 < lgSet.card := by omega
    obtain ⟨p1, hp1, p2, hp2, hne⟩ := Finset.one_lt_card.mp hge2
    rcases Finset.mem_filter.mp hp1 with ⟨hpf1, hgt1⟩
    rcases Finset.mem_filter.mp hp2 with ⟨hpf2, hgt2⟩
    have hpp1 := Nat.prime_of_mem_primeFactors hpf1
    have hpp2 := Nat.prime_of_mem_primeFactors hpf2
    have hd1 := Nat.dvd_of_mem_primeFactors hpf1
    have hd2 := Nat.dvd_of_mem_primeFactors hpf2
    have hcop : Nat.Coprime p1 p2 := (Nat.coprime_primes hpp1 hpp2).mpr hne
    have hmul := hcop.mul_dvd_of_dvd_of_dvd hd1 hd2
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hs0) hmul
    have : (bound + 1) * (bound + 1) ≤ p1 * p2 := by nlinarith
    omega
  have hlg_val : ∀ p ∈ lgSet, s.factorization p = 1 := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpf, hgt⟩
    have hpp := Nat.prime_of_mem_primeFactors hpf
    have hpos : 1 ≤ s.factorization p := hpp.factorization_pos_of_dvd hs0 (Nat.dvd_of_mem_primeFactors hpf)
    have hlt2 : s.factorization p < 2 := by
      by_contra hge2
      have hsq : p ^ 2 ∣ s := (hpp.pow_dvd_iff_le_factorization hs0).mpr (by omega)
      have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hs0) hsq
      have : (bound + 1) * (bound + 1) ≤ p ^ 2 := by nlinarith
      omega
    omega
  have hlg_sum : ∑ p ∈ lgSet, s.factorization p = lgSet.card := by
    calc ∑ p ∈ lgSet, s.factorization p = ∑ p ∈ lgSet, 1 := Finset.sum_congr rfl hlg_val
      _ = lgSet.card := by simp
  rw [hlg_sum] at hsplit
  constructor
  · constructor
    · intro hsm0
      by_cases hs1 : s = 1
      · exact Or.inl hs1
      · right
        have hcf_pos : 1 ≤ ArithmeticFunction.cardFactors s := by
          have : 0 < s.primeFactorsList.length := by
            rw [List.length_pos_iff_ne_nil]
            intro hnil
            have := Nat.prod_primeFactorsList hs0
            rw [hnil, List.prod_nil] at this
            exact hs1 this.symm
          rw [ArithmeticFunction.cardFactors_apply]
          omega
        have hlg1 : lgSet.card = 1 := by omega
        have hcf1 : ArithmeticFunction.cardFactors s = 1 := by omega
        have hsp : s.Prime := ArithmeticFunction.cardFactors_eq_one_iff_prime.mp hcf1
        obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hlg1
        have hqmem : q ∈ lgSet := by rw [hq]; exact Finset.mem_singleton_self q
        rcases Finset.mem_filter.mp hqmem with ⟨hqpf, hqgt⟩
        have hqp := Nat.prime_of_mem_primeFactors hqpf
        have hqd := Nat.dvd_of_mem_primeFactors hqpf
        have hqs : q = s := (Nat.prime_dvd_prime_iff_eq hqp hsp).mp hqd
        exact ⟨hsp, by omega⟩
    · intro h
      rcases h with rfl | ⟨hsp, hgt⟩
      · simp [sm]
      · rw [hsm_eq]
        apply Finset.sum_eq_zero
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpf, hle⟩
        have hpp := Nat.prime_of_mem_primeFactors hpf
        have hpd := Nat.dvd_of_mem_primeFactors hpf
        have := (Nat.prime_dvd_prime_iff_eq hpp hsp).mp hpd
        omega
  · constructor
    · intro hsm1
      by_cases hlg0 : lgSet.card = 0
      · left
        have hcf1 : ArithmeticFunction.cardFactors s = 1 := by omega
        have hsp : s.Prime := ArithmeticFunction.cardFactors_eq_one_iff_prime.mp hcf1
        have hle : s ≤ bound := by
          by_contra hgt
          have hmem : s ∈ lgSet := Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hsp, dvd_refl s, hs0⟩, hgt⟩
          have : 0 < lgSet.card := Finset.card_pos.mpr ⟨s, hmem⟩
          omega
        exact hcomp_pr s hle hsp hodd
      · right
        have hlg1 : lgSet.card = 1 := by omega
        obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hlg1
        have hqmem : q ∈ lgSet := by rw [hq]; exact Finset.mem_singleton_self q
        rcases Finset.mem_filter.mp hqmem with ⟨hqpf, hqgt⟩
        exact ⟨by omega, q, Nat.prime_of_mem_primeFactors hqpf, by omega, Nat.dvd_of_mem_primeFactors hqpf⟩
    · intro h
      rcases h with hs_mem | ⟨hcf2, q, hqp, hqgt, hqd⟩
      · have hsp := (hmem_pr s hs_mem).1
        have hcf1 : ArithmeticFunction.cardFactors s = 1 := ArithmeticFunction.cardFactors_apply_prime hsp
        have hlg0 : lgSet.card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro p hp hgt
          have hpp := Nat.prime_of_mem_primeFactors hp
          have hpd := Nat.dvd_of_mem_primeFactors hp
          have hps : p = s := (Nat.prime_dvd_prime_iff_eq hpp hsp).mp hpd
          have hle := (hmem_pr s hs_mem).2.2
          omega
        omega
      · have hqmem : q ∈ lgSet := Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hqp, hqd, hs0⟩, by omega⟩
        have hlg1 : lgSet.card = 1 := by
          have : 1 ≤ lgSet.card := Finset.card_pos.mpr ⟨q, hqmem⟩
          omega
        omega

private def primeDigit (q : ℕ) : ℕ := if q.Prime then 1 else 0
private def oddPrimeDigit (j : ℕ) : ℕ := if (2 * j + 1).Prime then 1 else 0
private def oddSemiDigit (j : ℕ) : ℕ := if ArithmeticFunction.cardFactors (2 * j + 1) = 2 then 1 else 0

private lemma primeDigit_sum_le_mod6 (m k : ℕ) (hmk : m ≤ 6 * k) :
    ∑ j ∈ Finset.range m, primeDigit j ≤ 2 + 2 * k := by
  have h1 : ∑ j ∈ Finset.range m, primeDigit j = ((Finset.range m).filter Nat.Prime).card := by
    rw [Finset.card_filter]
    apply Finset.sum_congr rfl
    intro j _; rfl
  rw [h1]
  let A : Finset ℕ := ({2, 3} : Finset ℕ)
  let B1 : Finset ℕ := (Finset.range k).image (fun t => 6 * t + 1)
  let B5 : Finset ℕ := (Finset.range k).image (fun t => 6 * t + 5)
  have hsub : (Finset.range m).filter Nat.Prime ⊆ (A ∪ B1) ∪ B5 := by
    intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hqr, hqp⟩
    rw [Finset.mem_range] at hqr
    by_cases hq2 : q = 2
    · subst hq2; exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [A]))
    · by_cases hq3 : q = 3
      · subst hq3; exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [A]))
      · have hnot2 : ¬ 2 ∣ q := fun hd => hq2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hqp).mp hd).symm
        have hnot3 : ¬ 3 ∣ q := fun hd => hq3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hqp).mp hd).symm
        have hmod : q % 6 = 1 ∨ q % 6 = 5 := by omega
        rcases hmod with h1m | h5m
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨q / 6, Finset.mem_range.mpr (by omega), by omega⟩))
        · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨q / 6, Finset.mem_range.mpr (by omega), by omega⟩)
  have hcA : A.card ≤ 2 := by dsimp only [A]; decide
  have hc1 : B1.card ≤ k := by
    dsimp only [B1]
    simpa using Finset.card_image_le (s := Finset.range k) (f := fun t => 6 * t + 1)
  have hc5 : B5.card ≤ k := by
    dsimp only [B5]
    simpa using Finset.card_image_le (s := Finset.range k) (f := fun t => 6 * t + 5)
  have hu1 := Finset.card_union_le A B1
  have hu2 := Finset.card_union_le (A ∪ B1) B5
  have hle := Finset.card_le_card hsub
  omega

private lemma primeDigit_sum_lt_two_pow_16 (m : ℕ) (hm : m ≤ 161449) :
    ∑ j ∈ Finset.range m, primeDigit j < 2 ^ 16 := by
  have h := primeDigit_sum_le_mod6 m 26909 (by omega)
  omega

private lemma conv_bound_le_primeSum {m n : ℕ} (f : ℕ → ℕ) (hf : ∀ i, f i ≤ 1) (hn : n ≤ 161449) (k : ℕ) :
    convolution m n f primeDigit k < 2 ^ 16 := by
  rw [convolution_right]
  have hle : ∑ j ∈ Finset.range n, (if j ≤ k ∧ k - j < m then f (k - j) * primeDigit j else 0) ≤
      ∑ j ∈ Finset.range n, primeDigit j := by
    apply Finset.sum_le_sum
    intro j _
    split
    · have := hf (k - j)
      have : f (k - j) * primeDigit j ≤ 1 * primeDigit j := Nat.mul_le_mul_right _ this
      simpa using this
    · exact Nat.zero_le _
  exact lt_of_le_of_lt hle (primeDigit_sum_lt_two_pow_16 n hn)

/-! ## Part 1: Exact low range `P < 322898` (`k < M_lo = 161449`) using 1-bit sieve + SWAR -/

private def primeMask (m : ℕ) : ℕ :=
  let comp := sieveOr m smallPrimesG
  let all := (1 <<< m) - 1
  ((all ^^^ comp) ||| maskOfList smallPrimesG) &&& (all ^^^ 2)

private lemma primeMask_testBit {m : ℕ} (hm401 : 401 < m) (hm : m ≤ M_lo) (q : ℕ) :
    (primeMask m).testBit q = decide (q < m ∧ q.Prime) := by
  unfold primeMask
  dsimp only
  have hspec := smallPrimesG_spec
  have hpos : ∀ p ∈ smallPrimesG, 1 ≤ p := fun p hp => (hspec.2.1 p hp).1.one_le
  have hall : ((1 <<< m) - 1).testBit q = decide (q < m) := by
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
  have h2 : (2 : ℕ).testBit q = decide (q = 1) := by
    have h := Nat.testBit_two_pow (n := 1) (m := q)
    simpa [pow_one, eq_comm] using h
  rw [Nat.testBit_land, Nat.testBit_lor, Nat.testBit_xor, Nat.testBit_xor, hall, h2,
      sieveOr_testBit m smallPrimesG hpos q, maskOfList_testBit smallPrimesG q]
  by_cases hqm : q < m
  · by_cases hq1 : q = 1
    · subst hq1
      simp [hqm, Nat.not_prime_one]
    · by_cases hqp : q.Prime
      · by_cases hq401 : q ≤ 401
        · have hmem := hspec.2.2 q hq401 hqp
          simp [hqm, hq1, hqp, hmem]
        · have hnd : ¬ ∃ p ∈ smallPrimesG, p ∣ q := by
            rintro ⟨p, hp, hd⟩
            have hpp := (hspec.2.1 p hp).1
            have hple := (hspec.2.1 p hp).2
            have := (Nat.prime_dvd_prime_iff_eq hpp hqp).mp hd
            omega
          simp [hqm, hq1, hqp, hnd]
      · have hnot : q ∉ smallPrimesG := fun hm => hqp (hspec.2.1 q hm).1
        have hex : ∃ p ∈ smallPrimesG, p ∣ q := by
          by_cases hq0 : q = 0
          · subst hq0; exact ⟨2, by decide, dvd_zero 2⟩
          · have hmf_p : q.minFac.Prime := Nat.minFac_prime (by omega)
            have hmf_d : q.minFac ∣ q := Nat.minFac_dvd q
            have hsq := Nat.minFac_sq_le_self (by omega) hqp
            have hle : q.minFac ≤ 401 := by
              have : q < 161449 := lt_of_lt_of_le hqm hm
              nlinarith
            exact ⟨q.minFac, hspec.2.2 q.minFac hle hmf_p, hmf_d⟩
        simp [hqm, hq1, hqp, hnot, hex]
  · have hnot : q ∉ smallPrimesG := fun hmem => by have := (hspec.2.1 q hmem).2; omega
    simp [hqm, hnot]

private def G_lo_word : ℕ :=
  swarApply (swarMasks 18 18) (primeMask M_lo)

private lemma G_lo_word_eq_pack : G_lo_word = pack B M_lo primeDigit := by
  unfold G_lo_word
  rw [swarApply_eq_pack 18 (fun q => decide (q < M_lo ∧ q.Prime)) (primeMask M_lo)
      (fun q => by
        rw [primeMask_testBit (by decide) (le_refl M_lo)]
        by_cases h : q < M_lo
        · have h18 : q < 262144 := by dsimp [M_lo] at h; omega
          simp [h, h18]
        · simp [h])]
  rw [pack_pad B M_lo (2 ^ 18) (by decide)]
  apply pack_congr
  intro q _
  by_cases h1 : q < M_lo <;> by_cases h2 : q.Prime <;> simp [h1, h2, primeDigit]

private def oddSmallSemisLoIdx : List ℕ :=
  oddPrimesLo.flatMap fun p =>
    (oddPrimesLo.filter fun q => decide (p ≤ q ∧ p * q < 322898)).map fun q => (p * q - 1) / 2

private lemma oddSmallSemisLoIdx_spec (j : ℕ) (hj : j < M_lo) :
    j ∈ oddSmallSemisLoIdx ↔
      ArithmeticFunction.cardFactors (2 * j + 1) = 2 ∧
      ∀ q : ℕ, q.Prime → q ∣ (2 * j + 1) → q ≤ 569 := by
  unfold oddSmallSemisLoIdx
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨p, hp, q, ⟨hq, _, _⟩, heq⟩
    have hpp := (oddPrimesLo_spec.2.1 p hp).1
    have hpq := (oddPrimesLo_spec.2.1 q hq).1
    have hodd : Odd (p * q) := (oddPrimesLo_spec.2.1 p hp).2.1.mul (oddPrimesLo_spec.2.1 q hq).2.1
    have hmul : p * q = 2 * j + 1 := by rcases hodd with ⟨r, hr⟩; omega
    rw [← hmul]
    refine ⟨?_, ?_⟩
    · rw [ArithmeticFunction.cardFactors_mul hpp.ne_zero hpq.ne_zero,
          ArithmeticFunction.cardFactors_apply_prime hpp,
          ArithmeticFunction.cardFactors_apply_prime hpq]
    · intro r hr hrd
      rcases hr.dvd_mul.mp hrd with h1 | h2
      · rw [(Nat.prime_dvd_prime_iff_eq hr hpp).mp h1]; exact (oddPrimesLo_spec.2.1 p hp).2.2
      · rw [(Nat.prime_dvd_prime_iff_eq hr hpq).mp h2]; exact (oddPrimesLo_spec.2.1 q hq).2.2
  · rintro ⟨hcf2, hle569⟩
    have hlen : (2 * j + 1).primeFactorsList.length = 2 := by
      simpa [ArithmeticFunction.cardFactors_apply] using hcf2
    rcases List.length_eq_two.mp hlen with ⟨a, b, hab⟩
    have hprod : a * b = 2 * j + 1 := by
      have hp := Nat.prod_primeFactorsList (by omega : 2 * j + 1 ≠ 0)
      rw [hab] at hp; simpa using hp
    have ha_p : a.Prime := Nat.prime_of_mem_primeFactorsList (hab ▸ List.mem_cons_self ..)
    have hb_p : b.Prime := Nat.prime_of_mem_primeFactorsList (hab ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have ha_le : a ≤ 569 := hle569 a ha_p (hprod ▸ dvd_mul_right a b)
    have hb_le : b ≤ 569 := hle569 b hb_p (hprod ▸ dvd_mul_left b a)
    have ha_odd : Odd a := by
      by_contra hev
      have h2s : 2 ∣ 2 * j + 1 := (even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hev)).trans (hprod ▸ dvd_mul_right a b)
      omega
    have hb_odd : Odd b := by
      by_contra hev
      have h2s : 2 ∣ 2 * j + 1 := (even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hev)).trans (hprod ▸ dvd_mul_left b a)
      omega
    have ha_m := oddPrimesLo_spec.2.2 a ha_le ha_p ha_odd
    have hb_m := oddPrimesLo_spec.2.2 b hb_le hb_p hb_odd
    rcases le_total a b with h | h
    · exact ⟨a, ha_m, b, ⟨hb_m, h, by dsimp [M_lo] at hj; omega⟩, by omega⟩
    · exact ⟨b, hb_m, a, ⟨ha_m, h, by dsimp [M_lo] at hj; rw [Nat.mul_comm]; omega⟩, by rw [Nat.mul_comm]; omega⟩

private def oddPrimesLoMask : ℕ :=
  maskOfList (oddPrimesLo.map fun p => (p - 1) / 2)

private lemma oddPrimesLoMask_testBit (j : ℕ) :
    oddPrimesLoMask.testBit j = decide (2 * j + 1 ∈ oddPrimesLo) := by
  unfold oddPrimesLoMask
  rw [maskOfList_testBit]
  have hiff : j ∈ oddPrimesLo.map (fun p => (p - 1) / 2) ↔ 2 * j + 1 ∈ oddPrimesLo := by
    simp only [List.mem_map]
    constructor
    · rintro ⟨p, hp, rfl⟩
      rcases (oddPrimesLo_spec.2.1 p hp).2.1 with ⟨r, rfl⟩
      have : 2 * ((2 * r + 1 - 1) / 2) + 1 = 2 * r + 1 := by omega
      rwa [this]
    · intro hmem; exact ⟨2 * j + 1, hmem, by omega⟩
  simp [hiff]

private def loSieveRes : ℕ × ℕ :=
  sieve1 M_lo 0 (primeAndSqPairs oddPrimesLo 322898)

private def P_odd_lo_mask : ℕ :=
  let all := (1 <<< M_lo) - 1
  ((all ^^^ loSieveRes.1) ||| oddPrimesLoMask) &&& (all ^^^ 1)

private def F_lo_mask : ℕ :=
  let all := (1 <<< M_lo) - 1
  (((loSieveRes.1 ^^^ loSieveRes.2) &&& (all ^^^ oddPrimesLoMask)) ||| maskOfList oddSmallSemisLoIdx) &&& all

private def P_odd_lo_word : ℕ := swarApply (swarMasks 18 18) P_odd_lo_mask
private def F_lo_word : ℕ := swarApply (swarMasks 18 18) F_lo_mask

private lemma P_odd_and_F_lo_eq_pack :
    P_odd_lo_word = pack B M_lo oddPrimeDigit ∧ F_lo_word = pack B M_lo oddSemiDigit := by
  have hpr : ∀ p ∈ oddPrimesLo, p.Prime ∧ Odd p := fun p hp =>
    ⟨(oddPrimesLo_spec.2.1 p hp).1, (oddPrimesLo_spec.2.1 p hp).2.1⟩
  have hpos := primeAndSqPairs_pos oddPrimesLo 322898 hpr
  have hall : ∀ j : ℕ, ((1 <<< M_lo) - 1).testBit j = decide (j < M_lo) := fun j => by
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
  have h1 : ∀ j : ℕ, (1 : ℕ).testBit j = decide (j = 0) := fun j => by
    have h := Nat.testBit_two_pow (n := 0) (m := j)
    simpa [pow_zero, eq_comm] using h
  have hPmask : ∀ j : ℕ, P_odd_lo_mask.testBit j = (decide (j < 2 ^ 18) && decide (j < M_lo ∧ (2 * j + 1).Prime)) := by
    intro j
    unfold P_odd_lo_mask loSieveRes
    dsimp only
    rw [Nat.testBit_land, Nat.testBit_lor, Nat.testBit_xor, Nat.testBit_xor, hall j, h1 j, oddPrimesLoMask_testBit j]
    have hsb := sieve1_testBit M_lo 0 (primeAndSqPairs oddPrimesLo 322898) hpos j
    rw [hsb.1]
    by_cases hj : j < M_lo
    · have hj18 : j < 262144 := by dsimp [M_lo] at hj; omega
      have hcnt := (primeAndSqPairs_count oddPrimesLo 322898 oddPrimesLo_spec.1 hpr (j := j) (by dsimp [M_lo] at hj; omega)).1
      have hsp := (odd_omega_split_gen oddPrimesLo 569 oddPrimesLo_spec.2.1 oddPrimesLo_spec.2.2
        (s := 2 * j + 1) ⟨j, rfl⟩ (by dsimp [M_lo] at hj; omega)).1
      simp only [Nat.zero_add] at hsb ⊢
      set cnt := ((primeAndSqPairs oddPrimesLo 322898).filter fun x => decide (x.1 ≤ j ∧ x.2 ∣ j - x.1)).length
      by_cases hj0 : j = 0
      · subst hj0; simp [hj, Nat.not_prime_one]
      · by_cases hp : (2 * j + 1).Prime
        · by_cases hle : 2 * j + 1 ≤ 569
          · have hmem := oddPrimesLo_spec.2.2 _ hle hp ⟨j, rfl⟩
            simp [hj, hj18, hj0, hp, hmem]
          · have hsm0 : (∑ p ∈ oddPrimesLo.toFinset, (2 * j + 1).factorization p) = 0 := hsp.mpr (Or.inr ⟨hp, by omega⟩)
            have hc0 : ¬ 1 ≤ cnt := by omega
            simp [hj, hj18, hj0, hp, hc0]
        · have hnot : 2 * j + 1 ∉ oddPrimesLo := fun hm => hp (oddPrimesLo_spec.2.1 _ hm).1
          have hsmne : (∑ p ∈ oddPrimesLo.toFinset, (2 * j + 1).factorization p) ≠ 0 := by
            intro h0; rcases hsp.mp h0 with h1s | ⟨hp2, _⟩ <;> [omega; exact hp hp2]
          have hc1 : 1 ≤ cnt := by omega
          simp [hj, hj0, hp, hnot, hc1]
    · have hnot : 2 * j + 1 ∉ oddPrimesLo := fun hm => by have := (oddPrimesLo_spec.2.1 _ hm).2.2; dsimp [M_lo] at hj; omega
      simp [hj, hnot]
  have hFmask : ∀ j : ℕ, F_lo_mask.testBit j =
      (decide (j < 2 ^ 18) && decide (j < M_lo ∧ ArithmeticFunction.cardFactors (2 * j + 1) = 2)) := by
    intro j
    unfold F_lo_mask loSieveRes
    dsimp only
    rw [Nat.testBit_land, Nat.testBit_lor, Nat.testBit_land, Nat.testBit_xor, Nat.testBit_xor,
        hall j, oddPrimesLoMask_testBit j, maskOfList_testBit]
    have hsb := sieve1_testBit M_lo 0 (primeAndSqPairs oddPrimesLo 322898) hpos j
    rw [hsb.1, hsb.2]
    by_cases hj : j < M_lo
    · have hj18 : j < 262144 := by dsimp [M_lo] at hj; omega
      have hcnt := (primeAndSqPairs_count oddPrimesLo 322898 oddPrimesLo_spec.1 hpr (j := j) (by dsimp [M_lo] at hj; omega)).2
      have hsp := (odd_omega_split_gen oddPrimesLo 569 oddPrimesLo_spec.2.1 oddPrimesLo_spec.2.2
        (s := 2 * j + 1) ⟨j, rfl⟩ (by dsimp [M_lo] at hj; omega)).2
      have hss := oddSmallSemisLoIdx_spec j hj
      simp only [Nat.zero_add] at hsb ⊢
      set cnt := ((primeAndSqPairs oddPrimesLo 322898).filter fun x => decide (x.1 ≤ j ∧ x.2 ∣ j - x.1)).length
      have hxor : (decide (j < M_lo ∧ 1 ≤ cnt) ^^ decide (j < M_lo ∧ 2 ≤ cnt)) = decide (cnt = 1) := by
        by_cases h1c : 1 ≤ cnt <;> by_cases h2c : 2 ≤ cnt <;> simp [hj, h1c, h2c] <;> omega
      rw [hxor]
      by_cases hmemP : 2 * j + 1 ∈ oddPrimesLo
      · have hcf1 : ArithmeticFunction.cardFactors (2 * j + 1) = 1 :=
          ArithmeticFunction.cardFactors_apply_prime (oddPrimesLo_spec.2.1 _ hmemP).1
        have hnotS : j ∉ oddSmallSemisLoIdx := fun hm => by have := (hss.mp hm).1; omega
        simp [hj, hmemP, hcf1, hnotS]
      · by_cases hcf2 : ArithmeticFunction.cardFactors (2 * j + 1) = 2
        · by_cases hlg : ∃ q : ℕ, q.Prime ∧ 569 < q ∧ q ∣ (2 * j + 1)
          · have hcnt1 : cnt = 1 := hcnt.mpr (hsp.mpr (Or.inr ⟨hcf2, hlg⟩))
            simp [hj, hj18, hmemP, hcf2, hcnt1]
          · have hall569 : ∀ q : ℕ, q.Prime → q ∣ (2 * j + 1) → q ≤ 569 := by
              intro q hqp hqd; by_contra hgt; exact hlg ⟨q, hqp, by omega, hqd⟩
            have hmemS : j ∈ oddSmallSemisLoIdx := hss.mpr ⟨hcf2, hall569⟩
            simp [hj, hj18, hmemP, hcf2, hmemS]
        · have hnotS : j ∉ oddSmallSemisLoIdx := fun hm => hcf2 (hss.mp hm).1
          have hcntne : cnt ≠ 1 := by
            intro hc1
            rcases hsp.mp (hcnt.mp hc1) with hp | ⟨hcf2', _⟩
            · exact hmemP hp
            · exact hcf2 hcf2'
          simp [hj, hmemP, hcf2, hnotS, hcntne]
    · simp [hj]
  constructor
  · unfold P_odd_lo_word
    rw [swarApply_eq_pack 18 _ P_odd_lo_mask hPmask, pack_pad B M_lo (2 ^ 18) (by decide)]
    apply pack_congr
    intro j _
    by_cases h1 : j < M_lo <;> by_cases h2 : (2 * j + 1).Prime <;> simp [h1, h2, oddPrimeDigit]
  · unfold F_lo_word
    rw [swarApply_eq_pack 18 _ F_lo_mask hFmask, pack_pad B M_lo (2 ^ 18) (by decide)]
    apply pack_congr
    intro j _
    by_cases h1 : j < M_lo <;> by_cases h2 : ArithmeticFunction.cardFactors (2 * j + 1) = 2 <;> simp [h1, h2, oddSemiDigit]

private def H_lo_trim : ℕ :=
  (F_lo_word * G_lo_word) % (1 <<< (17 * M_lo))

private lemma conv_lo_eq_ways {k : ℕ} (hk : k < M_lo) :
    convolution M_lo M_lo oddSemiDigit primeDigit k = ways (2 * k + 1) := by
  rw [convolution_right]
  unfold ways
  have hfilt : (∑ j ∈ Finset.range M_lo,
      if j ≤ k ∧ k - j < M_lo then oddSemiDigit (k - j) * primeDigit j else 0) =
      ((Finset.range M_lo).filter fun q => q ≤ k ∧ q.Prime ∧
        ArithmeticFunction.cardFactors (2 * (k - q) + 1) = 2).card := by
    rw [Finset.card_filter]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    by_cases hjk : j ≤ k
    · have hkj : k - j < M_lo := by omega
      by_cases hjp : j.Prime <;> by_cases hsemi : ArithmeticFunction.cardFactors (2 * (k - j) + 1) = 2
      all_goals simp [hjk, hkj, hjp, hsemi, oddSemiDigit, primeDigit]
    · simp [hjk]
  rw [hfilt]
  apply congrArg Finset.card
  ext q
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hqM, hqk, hqp, hcf⟩
    have heq : 2 * k + 1 - 2 * q = 2 * (k - q) + 1 := by omega
    exact ⟨by omega, hqp, by omega, by rwa [heq]⟩
  · rintro ⟨hq2k, hqp, h2q, hcf⟩
    have hqk : q ≤ k := by omega
    have heq : 2 * k + 1 - 2 * q = 2 * (k - q) + 1 := by omega
    rw [heq] at hcf
    exact ⟨by omega, hqk, hqp, hcf⟩

private lemma H_lo_trim_eq_pack :
    H_lo_trim = pack B M_lo (fun k => ways (2 * k + 1)) := by
  unfold H_lo_trim
  rw [P_odd_and_F_lo_eq_pack.2, G_lo_word_eq_pack, pack_mul, shl_one_eq_pow_lane, ← B]
  have hbound : ∀ k < M_lo + M_lo, convolution M_lo M_lo oddSemiDigit primeDigit k < B := by
    intro k _
    have h1 := conv_bound_le_primeSum (m := M_lo) oddSemiDigit (fun i => by unfold oddSemiDigit; split <;> omega) (le_refl M_lo) k
    change _ < 2 ^ 17; omega
  rw [pack_mod_prefix (by decide : 0 < B) (by omega) _ hbound]
  exact pack_congr (fun k hk => conv_lo_eq_ways hk)

private lemma digit_land (X Y k : ℕ) :
    (X &&& Y) / B ^ k % B = (X / B ^ k % B) &&& (Y / B ^ k % B) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [B, ← Nat.pow_mul]
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.testBit_land]
  by_cases hi : i < 17 <;> simp [hi]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private lemma low_range_ok :
    let h := H_lo_trim
    let p := P_odd_lo_word
    (equalLevelBits 16 M_lo 41 h / 2 ^ 16) &&& p = 0 ∧
    (equalLevelBits 16 M_lo 666 h / 2 ^ 16) &&& p = 0 ∧
    (equalLevelBits 16 M_lo 1277 h / 2 ^ 16) &&& p = 0 ∧
    (equalLevelBits 16 M_lo 2701 h / 2 ^ 16) &&& p = 0 := by
  decide +kernel

private lemma low_range_no_level {level k : ℕ} (hl : level < 2 ^ 16) (hk : k < M_lo)
    (hp : (2 * k + 1).Prime)
    (hzero : (equalLevelBits 16 M_lo level H_lo_trim / 2 ^ 16) &&& P_odd_lo_word = 0) :
    ways (2 * k + 1) ≠ level := by
  intro heq
  have hways_lt : ∀ j < M_lo, ways (2 * j + 1) < 2 ^ 16 := by
    intro j hj
    rw [← conv_lo_eq_ways hj]
    exact conv_bound_le_primeSum (m := M_lo) oddSemiDigit (fun i => by unfold oddSemiDigit; split <;> omega) (le_refl M_lo) j
  have hB : B = 2 ^ (16 + 1) := rfl
  have hdig := congrArg (fun X => X / B ^ k % B) hzero
  rw [digit_land, H_lo_trim_eq_pack, hB, equalLevel_div_eq_width 16 M_lo level (fun j => ways (2 * j + 1)) hways_lt hl, ← hB,
      P_odd_and_F_lo_eq_pack.1] at hdig
  rw [digit_pack (fun j => if ways (2 * j + 1) = level then 1 else 0) (by decide)
      (fun j _ => by split <;> decide) hk] at hdig
  rw [digit_pack oddPrimeDigit (by decide)
      (fun j _ => by unfold oddPrimeDigit; split <;> decide) hk] at hdig
  simp [heq, oddPrimeDigit, hp] at hdig

/-! ## Part 2: High range `322899 ≤ P ≤ 8388607` (`161449 ≤ k < M_hi = 4194304`) using 1-bit sieve + SWAR -/

private def G_hi_word : ℕ :=
  swarApply (swarMasks 18 18) (primeMask C_hi)

private lemma G_hi_word_eq_pack : G_hi_word = pack B C_hi primeDigit := by
  unfold G_hi_word
  rw [swarApply_eq_pack 18 (fun q => decide (q < C_hi ∧ q.Prime)) (primeMask C_hi)
      (fun q => by
        rw [primeMask_testBit (by decide) (by decide : C_hi ≤ M_lo)]
        by_cases h : q < C_hi
        · have h18 : q < 262144 := by dsimp [C_hi] at h; omega
          simp [h, h18]
        · simp [h])]
  rw [pack_pad B C_hi (2 ^ 18) (by decide)]
  apply pack_congr
  intro q _
  by_cases h1 : q < C_hi <;> by_cases h2 : q.Prime <;> simp [h1, h2, primeDigit]

private def oddPrimeAndSqHi : List (ℕ × ℕ) :=
  primeAndSqPairs oddPrimesHi 8388608

private def winStart (w : ℕ) : ℕ := 161449 + 262144 * w
private def winCount (w : ℕ) : ℕ := min 262144 (4194304 - winStart w)
private def winBase (w : ℕ) : ℕ := winStart w - C_hi
private def winLenF (w : ℕ) : ℕ := winCount w + C_hi

private def F_win17 (masks19 : List (ℕ × ℕ × ℕ)) (w : ℕ) : ℕ :=
  let r := sieve1 (winLenF w) (winBase w) oddPrimeAndSqHi
  swarApply masks19 (r.1 ^^^ r.2)

private def winGate (gHi : ℕ) (masks19 : List (ℕ × ℕ × ℕ)) (w : ℕ) : Bool :=
  let cnt := winCount w
  let hWin := ((F_win17 masks19 w * gHi) >>> (17 * C_hi)) % (1 <<< (17 * cnt))
  let pad := repeated 16 cnt (2 ^ 16 - 2702)
  let guard := repeated 16 cnt (2 ^ 16)
  thresholdBits hWin pad guard == guard

private def checkHighWins (gHi : ℕ) (masks19 : List (ℕ × ℕ × ℕ)) : ℕ → Bool
  | 0 => true
  | w + 1 => winGate gHi masks19 w && checkHighWins gHi masks19 w

private lemma checkHighWins_sound (gHi : ℕ) (masks19 : List (ℕ × ℕ × ℕ)) :
    ∀ n : ℕ, checkHighWins gHi masks19 n = true → ∀ w < n, winGate gHi masks19 w = true := by
  intro n
  induction n with
  | zero => intro _ w hw; omega
  | succ n ih =>
    intro h w hw
    unfold checkHighWins at h
    rw [Bool.and_eq_true] at h
    by_cases hwn : w = n
    · subst hwn; exact h.1
    · exact ih h.2 w (by omega)

private def hiSemiDigit (j : ℕ) : ℕ :=
  if (∑ p ∈ oddPrimesHi.toFinset, (2 * j + 1).factorization p) = 1 then 1 else 0

private lemma hiSemiDigit_le_oddSemiDigit {j : ℕ} (hge : 1449 ≤ j) (hlt : j < M_hi) :
    hiSemiDigit j ≤ oddSemiDigit j := by
  unfold hiSemiDigit oddSemiDigit
  split
  · rename_i h1
    have hsp := (odd_omega_split_gen oddPrimesHi 2897 oddPrimesHi_spec.2.1 oddPrimesHi_spec.2.2
      (s := 2 * j + 1) ⟨j, rfl⟩ (by dsimp [M_hi] at hlt; omega)).2
    rcases hsp.mp h1 with hmem | ⟨hcf2, _⟩
    · have := (oddPrimesHi_spec.2.1 _ hmem).2.2; omega
    · simp [hcf2]
  · exact Nat.zero_le _

private lemma F_win17_eq_pack {w : ℕ} (hw : w < 16) :
    F_win17 (swarMasks 19 19) w = pack B (2 ^ 19) (fun i => if i < winLenF w then hiSemiDigit (winBase w + i) else 0) := by
  have hpr : ∀ p ∈ oddPrimesHi, p.Prime ∧ Odd p := fun p hp =>
    ⟨(oddPrimesHi_spec.2.1 p hp).1, (oddPrimesHi_spec.2.1 p hp).2.1⟩
  have hpos := primeAndSqPairs_pos oddPrimesHi 8388608 hpr
  have hlen_le : winLenF w ≤ 2 ^ 19 := by unfold winLenF winCount C_hi; omega
  have htop : winBase w + winLenF w ≤ M_hi := by unfold winBase winLenF winCount winStart C_hi M_hi; omega
  unfold F_win17
  dsimp only
  have hmask : ∀ i : ℕ, ((sieve1 (winLenF w) (winBase w) oddPrimeAndSqHi).1 ^^^
      (sieve1 (winLenF w) (winBase w) oddPrimeAndSqHi).2).testBit i =
      (decide (i < 2 ^ 19) && decide (i < winLenF w ∧ (∑ p ∈ oddPrimesHi.toFinset, (2 * (winBase w + i) + 1).factorization p) = 1)) := by
    intro i
    rw [Nat.testBit_xor]
    have hsb := sieve1_testBit (winLenF w) (winBase w) oddPrimeAndSqHi hpos i
    rw [hsb.1, hsb.2]
    by_cases hi : i < winLenF w
    · have hi19 : i < 524288 := by omega
      have hlt_s : 2 * (winBase w + i) + 1 < 8388608 := by dsimp [M_hi] at htop; omega
      set cnt := (oddPrimeAndSqHi.filter fun x => decide (x.1 ≤ winBase w + i ∧ x.2 ∣ (winBase w + i - x.1))).length
      have hcnt : cnt = 1 ↔ (∑ p ∈ oddPrimesHi.toFinset, (2 * (winBase w + i) + 1).factorization p) = 1 :=
        (primeAndSqPairs_count oddPrimesHi 8388608 oddPrimesHi_spec.1 hpr (j := winBase w + i) hlt_s).2
      have hxor : (decide (i < winLenF w ∧ 1 ≤ cnt) ^^ decide (i < winLenF w ∧ 2 ≤ cnt)) = decide (cnt = 1) := by
        by_cases h1c : 1 ≤ cnt <;> by_cases h2c : 2 ≤ cnt <;> simp [hi, h1c, h2c] <;> omega
      rw [hxor]
      simp [hi, hi19, hcnt]
    · simp [hi]
  rw [swarApply_eq_pack 19 _ _ hmask]
  apply pack_congr
  intro i _
  by_cases h1 : i < winLenF w <;>
    by_cases h2 : (∑ p ∈ oddPrimesHi.toFinset, (2 * (winBase w + i) + 1).factorization p) = 1 <;>
    simp [h1, h2, hiSemiDigit]

private lemma winGate_sound {w : ℕ} (hw : w < 16) (hok : winGate G_hi_word (swarMasks 19 19) w = true) :
    ∀ k : ℕ, winStart w ≤ k → k < winStart w + winCount w → 2702 ≤ ways (2 * k + 1) := by
  unfold winGate at hok
  dsimp only at hok
  have heq := beq_iff_eq.mp hok
  set fW : ℕ → ℕ := fun i => if i < winLenF w then hiSemiDigit (winBase w + i) else 0
  have hfW_le1 : ∀ i, fW i ≤ 1 := by
    intro i; unfold fW hiSemiDigit; split <;> (try split) <;> omega
  have hconv_lt : ∀ j, convolution (2 ^ 19) C_hi fW primeDigit j < 2 ^ 16 :=
    fun j => conv_bound_le_primeSum fW hfW_le1 (by decide : C_hi ≤ 161449) j
  have hconv_ltB : ∀ j < 2 ^ 19 + C_hi, convolution (2 ^ 19) C_hi fW primeDigit j < B := by
    intro j _; have := hconv_lt j; change _ < 2 ^ 17; omega
  have hslice : ((F_win17 (swarMasks 19 19) w * G_hi_word) >>> (17 * C_hi)) % (1 <<< (17 * winCount w)) =
      pack B (winCount w) (fun d => convolution (2 ^ 19) C_hi fW primeDigit (C_hi + d)) := by
    rw [F_win17_eq_pack hw, G_hi_word_eq_pack, pack_mul,
        Nat.shiftRight_eq_div_pow, Nat.pow_mul, ← B, shl_one_eq_pow_lane, ← B]
    have hcab : C_hi + winCount w ≤ 2 ^ 19 + C_hi := by unfold winCount; omega
    exact pack_slice (by decide : 0 < B) hcab _ hconv_ltB
  rw [hslice] at heq
  have hB : B = 2 ^ (16 + 1) := rfl
  rw [hB] at heq
  have hth := thresholdBits_eq 16 (winCount w) 2702
    (fun d => convolution (2 ^ 19) C_hi fW primeDigit (C_hi + d))
    (fun d _ => hconv_lt (C_hi + d)) (by decide : 2702 ≤ 2 ^ 16)
  rw [hth] at heq
  intro k hklo hkhi
  set d := k - winStart w
  have hd_lt : d < winCount w := by omega
  have hdig := congrArg (fun X => X / (2 ^ (16 + 1)) ^ d % (2 ^ (16 + 1))) heq
  rw [digit_pack (fun d => if 2702 ≤ convolution (2 ^ 19) C_hi fW primeDigit (C_hi + d) then 2 ^ 16 else 0)
      (by decide) (fun i _ => by split <;> decide) hd_lt] at hdig
  rw [repeated_eq_pack 16 (winCount w) (2 ^ 16)] at hdig
  rw [digit_pack (fun _ => 2 ^ 16) (by decide) (fun _ _ => by decide) hd_lt] at hdig
  have hge2702 : 2702 ≤ convolution (2 ^ 19) C_hi fW primeDigit (C_hi + d) := by
    by_contra hlt
    rw [if_neg hlt] at hdig
    norm_num at hdig
  have hle_ways : convolution (2 ^ 19) C_hi fW primeDigit (C_hi + d) ≤ ways (2 * k + 1) := by
    rw [convolution_right]
    unfold ways
    have h1 : (∑ j ∈ Finset.range C_hi, if j ≤ C_hi + d ∧ C_hi + d - j < 2 ^ 19 then fW (C_hi + d - j) * primeDigit j else 0) ≤
        ((Finset.range C_hi).filter fun q => q.Prime ∧ ArithmeticFunction.cardFactors (2 * (k - q) + 1) = 2).card := by
      rw [Finset.card_filter]
      apply Finset.sum_le_sum
      intro q hq
      rw [Finset.mem_range] at hq
      have hqle : q ≤ C_hi + d := by omega
      have hsub_lt : C_hi + d - q < winLenF w := by unfold winLenF; omega
      have hsub_lt19 : C_hi + d - q < 2 ^ 19 := by unfold winLenF winCount C_hi at *; omega
      have hwb : winBase w + C_hi = winStart w := by unfold winBase winStart C_hi; omega
      have hidx_eq : winBase w + (C_hi + d - q) = k - q := by omega
      have hws : 161449 ≤ winStart w := by unfold winStart; omega
      have hge1449 : 1449 ≤ k - q := by unfold C_hi at hq; omega
      have hws_top : winStart w + winCount w ≤ M_hi := by unfold winCount winStart M_hi; omega
      have hltMhi : k - q < M_hi := by omega
      rw [if_pos ⟨hqle, hsub_lt19⟩]
      dsimp only [fW]
      rw [if_pos hsub_lt, hidx_eq]
      have hsemi := hiSemiDigit_le_oddSemiDigit hge1449 hltMhi
      by_cases hqp : q.Prime <;> by_cases hcf : ArithmeticFunction.cardFactors (2 * (k - q) + 1) = 2
      · simp [hqp, hcf, primeDigit]
        exact le_trans hsemi (by simp [oddSemiDigit, hcf])
      · have h0 : hiSemiDigit (k - q) = 0 := by
          have : oddSemiDigit (k - q) = 0 := by simp [oddSemiDigit, hcf]
          omega
        simp [h0, hqp, hcf]
      · simp [primeDigit, hqp]
      · simp [primeDigit, hqp]
    have hsub : ((Finset.range C_hi).filter fun q => q.Prime ∧ ArithmeticFunction.cardFactors (2 * (k - q) + 1) = 2) ⊆
        ((Finset.range (2 * k + 1)).filter fun q => q.Prime ∧ 2 * q < 2 * k + 1 ∧ ArithmeticFunction.cardFactors (2 * k + 1 - 2 * q) = 2) := by
      intro q hq
      rcases Finset.mem_filter.mp hq with ⟨hqr, hqp, hcf⟩
      rw [Finset.mem_range] at hqr
      have hws : 161449 ≤ winStart w := by unfold winStart; omega
      have hkC : C_hi ≤ k := by unfold C_hi; omega
      have hkeq : 2 * k + 1 - 2 * q = 2 * (k - q) + 1 := by omega
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hqp, by omega, by rwa [hkeq]⟩
    exact le_trans h1 (Finset.card_le_card hsub)
  exact le_trans hge2702 hle_ways

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private lemma high_windows_ok : checkHighWins G_hi_word (swarMasks 19 19) 16 = true := by
  decide +kernel

private lemma ways_two : ways 2 = 0 := by
  unfold ways
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro q _ h
  have := h.1.two_le
  omega

theorem main_proof : OMA.R_oeis_a347259_R1.H2 := by
  intro P hP hPle
  by_cases hP2 : P = 2
  · subst hP2
    rw [ways_two]
    decide
  · have hPodd : P % 2 = 1 := by
      have h2 := hP.two_le
      have hnd : ¬ 2 ∣ P := fun hd => hP2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hP).mp hd).symm
      omega
    set k := (P - 1) / 2
    have hPeq : 2 * k + 1 = P := by omega
    rw [← hPeq] at hP ⊢
    by_cases hklo : k < M_lo
    · exact ⟨low_range_no_level (by decide) hklo hP low_range_ok.1,
             low_range_no_level (by decide) hklo hP low_range_ok.2.1,
             low_range_no_level (by decide) hklo hP low_range_ok.2.2.1,
             low_range_no_level (by decide) hklo hP low_range_ok.2.2.2⟩
    · set w := (k - 161449) / 262144
      have hw : w < 16 := by dsimp [w, M_lo] at *; omega
      have hlo : winStart w ≤ k := by unfold winStart; dsimp [w, M_lo] at *; omega
      have hhi : k < winStart w + winCount w := by unfold winCount winStart; dsimp [w, M_lo] at *; omega
      have hge := winGate_sound hw (checkHighWins_sound G_hi_word (swarMasks 19 19) 16 high_windows_ok w hw) k hlo hhi
      omega

end OMA.A347259H2

theorem OMA.solution : OMA.R_oeis_a347259_R1.H2 := OMA.A347259H2.main_proof
