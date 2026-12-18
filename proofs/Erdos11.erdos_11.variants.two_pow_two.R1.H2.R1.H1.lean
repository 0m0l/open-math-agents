import OMAReductions.R_Erdos11_erdos_11_variants_two_pow_two_R1_H2_R1
import Mathlib

-- Step Erdos11.erdos_11.variants.two_pow_two.R1.H2.R1.H1: every n = 5 (mod 8) below 10^7 is the sum
-- of a squarefree number and a power of 2.

/-!
A verified search. `PP` is the product of the primes below 3163 (`PL`), and 3163^2 > 10^7. For
0 < k < 10^7 put g = gcd(k, PP). If gcd(k / g, PP) = 1 then k is squarefree (`sf_sound`): a prime
p >= 3163 has p^2 > k; a prime p < 3163 with p^2 | k divides g, and p^2 does not divide g because
p^2 does not divide PP (`PL_chk`), so p divides k / g and PP, against the gcd. `ok n` tries
k = n - 2, n - 4, ..., n - 2^23. The kernel evaluates `ok (8 m + 5)` for all m < 1250000 in 63
blocks (`decide +kernel`).
-/

namespace E11Fin


/-- the primes below 3163 -/
def PL : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137]

/-- the product of the primes below 3163 -/
def PP : ℕ := 1952288231512821180849646463497487476214232347748986339820014055776464158169445174047970249343163890929430735102219820579938650811754241901106777290051536058287051474958004410279067958928563142048627451093842406367932283832701969096584457579413403978288506971604621377100989295563542231026550233130051876833933448085456717603547193107087097047325102035205235118909032826488385522978588346190374675601855448855028216729159209512087765178051965172587704509672318033189817786661876310276494643750256981268216818871768968857927546903252872297344598211355909426808693501768545496722426362119494041140015281370123083639430695255569832283152435580436413736500284750844403094498264218487772944045881937195503990945335455040369998163702524369941298775250563694295976445472324714647210302517480104292484605108752380702285541182565527405826215315048444193910488487900907146780182364883690183328204863219962970336294131465733565890648901906395690802336892496004811650720101472963291871787799946920986402793630342966291478140936354122948126654996758898550880652644293883325872918877409573490195108483479598863870635475525128051915429532446493795828395551930103745831345901053085590129388383134516232453681714395488019594241207190891812647691455155799849091188927033026363892992557273741868946201829822849099042870215377987102756124481529776990

/-- for 0 < k < 10^7: true only if k is squarefree -/
def sf (k : ℕ) : Bool := Nat.beq (Nat.gcd (Nat.div k (Nat.gcd k PP)) PP) 1

/-- some n - t, n - 2t, n - 4t, ... (fuel terms) passes the test -/
def okL (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, t => sf (Nat.sub n t) || okL n f (Nat.mul 2 t)

def ok (n : ℕ) : Bool := okL n 23 2

def allOk (a : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 => ok (Nat.add (Nat.mul 8 (Nat.add a n)) 5) && allOk a n


theorem PL_chk : PL.all (fun d => Nat.ble 2 d && Nat.beq (Nat.mod PP d) 0 &&
    !(Nat.beq (Nat.mod PP (Nat.mul d d)) 0)) = true := by decide +kernel

theorem PL_dvd : ∀ d ∈ PL, d ∣ PP := by
  intro d hd
  have h := List.all_eq_true.mp PL_chk d hd
  rw [Bool.and_eq_true, Bool.and_eq_true, Nat.beq_eq] at h
  exact Nat.dvd_of_mod_eq_zero h.1.2

theorem PL_ge2 : ∀ d ∈ PL, 2 ≤ d := by
  intro d hd
  have h := List.all_eq_true.mp PL_chk d hd
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  exact Nat.le_of_ble_eq_true h.1.1

theorem PL_nsq : ∀ d ∈ PL, ¬ d * d ∣ PP := by
  intro d hd hdvd
  have h := List.all_eq_true.mp PL_chk d hd
  rw [Bool.and_eq_true] at h
  have h2 := h.2
  have e : Nat.beq (Nat.mod PP (Nat.mul d d)) 0 = true := by
    rw [Nat.beq_eq]
    exact Nat.mod_eq_zero_of_dvd hdvd
  rw [e] at h2
  exact absurd h2 (by decide)

theorem cov_all : (List.range 3163).all (fun m => Nat.ble m 1 ||
    PL.any (fun d => Nat.beq (Nat.mod m d) 0)) = true := by
  decide +kernel

theorem cov (m : ℕ) (h1 : m < 3163) (h2 : 2 ≤ m) : ∃ d ∈ PL, m % d = 0 := by
  have h := List.all_eq_true.mp cov_all m (List.mem_range.mpr h1)
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · have := Nat.le_of_ble_eq_true h
    omega
  · obtain ⟨d, hd, he⟩ := List.any_eq_true.mp h
    rw [Nat.beq_eq] at he
    exact ⟨d, hd, he⟩

theorem mem_PL {p : ℕ} (hp : p.Prime) (h : p < 3163) : p ∈ PL := by
  obtain ⟨d, hd, he⟩ := cov p h hp.two_le
  have h2 := PL_ge2 d hd
  have h3 := hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero he)
  have h4 : d = p := by omega
  rw [← h4]
  exact hd

theorem sf_sound {k : ℕ} (h0 : 0 < k) (hk : k < 10000000) (h : sf k = true) : Squarefree k := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hdvd
  have hpk : p ∣ k := (Nat.dvd_mul_right p p).trans hdvd
  have hg : Nat.gcd (k / Nat.gcd k PP) PP = 1 := by
    have h' : Nat.beq (Nat.gcd (Nat.div k (Nat.gcd k PP)) PP) 1 = true := h
    rw [Nat.beq_eq] at h'
    exact h'
  by_cases hlt : p < 3163
  · have hmem := mem_PL hp hlt
    have hpP : p ∣ PP := PL_dvd p hmem
    have hpg : p ∣ Nat.gcd k PP := Nat.dvd_gcd hpk hpP
    have hgk : Nat.gcd k PP ∣ k := Nat.gcd_dvd_left k PP
    have hkm : Nat.gcd k PP * (k / Nat.gcd k PP) = k := Nat.mul_div_cancel' hgk
    have hpm : p ∣ k / Nat.gcd k PP := by
      by_contra hnd
      have hc : Nat.Coprime (p * p) (k / Nat.gcd k PP) :=
        Nat.Coprime.mul_left ((Nat.Prime.coprime_iff_not_dvd hp).mpr hnd)
          ((Nat.Prime.coprime_iff_not_dvd hp).mpr hnd)
      have h1 : p * p ∣ Nat.gcd k PP * (k / Nat.gcd k PP) := by
        rw [hkm]
        exact hdvd
      have h2 : p * p ∣ Nat.gcd k PP := hc.dvd_of_dvd_mul_right h1
      exact PL_nsq p hmem (h2.trans (Nat.gcd_dvd_right k PP))
    have h1 : p ∣ Nat.gcd (k / Nat.gcd k PP) PP := Nat.dvd_gcd hpm hpP
    rw [hg] at h1
    have := hp.two_le
    have := Nat.le_of_dvd (by omega) h1
    omega
  · have h1 : p * p ≤ k := Nat.le_of_dvd h0 hdvd
    have h2 : 3163 * 3163 ≤ p * p := Nat.mul_le_mul (by omega) (by omega)
    omega

theorem sf_zero : sf 0 = false := by decide +kernel

theorem okL_sound {n : ℕ} (hn : n < 10000000) : ∀ (f t : ℕ), (∃ l : ℕ, t = 2 ^ l) →
    okL n f t = true → ∃ k l : ℕ, Squarefree k ∧ n = k + 2 ^ l := by
  intro f
  induction f with
  | zero =>
    intro t _ h
    exact absurd h (by simp [okL])
  | succ f ih =>
    intro t ht h
    rw [okL, Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨l, hl⟩ := ht
      have hsub : Nat.sub n t = n - t := rfl
      rw [hsub] at h
      have hpos : 0 < n - t := by
        rcases Nat.eq_zero_or_pos (n - t) with h0 | h0
        · rw [h0, sf_zero] at h
          exact absurd h (by decide)
        · exact h0
      refine ⟨n - t, l, sf_sound hpos (by omega) h, ?_⟩
      rw [← hl]
      omega
    · obtain ⟨l, hl⟩ := ht
      refine ih (Nat.mul 2 t) ⟨l + 1, ?_⟩ h
      have hm : Nat.mul 2 t = 2 * t := rfl
      rw [hm, hl, pow_succ]
      ring

theorem ok_sound {n : ℕ} (hn : n < 10000000) (h : ok n = true) :
    ∃ k l : ℕ, Squarefree k ∧ n = k + 2 ^ l :=
  okL_sound hn 23 2 ⟨1, by norm_num⟩ h

theorem allOk_sound (a : ℕ) : ∀ n : ℕ, allOk a n = true → ∀ m : ℕ, a ≤ m → m < a + n →
    ok (8 * m + 5) = true := by
  intro n
  induction n with
  | zero =>
    intro _ m h1 h2
    omega
  | succ n ih =>
    intro h m h1 h2
    rw [allOk, Bool.and_eq_true] at h
    by_cases hm : m = a + n
    · have e : Nat.add (Nat.mul 8 (Nat.add a n)) 5 = 8 * m + 5 := by
        rw [hm]
        rfl
      rw [e] at h
      exact h.1
    · exact ih h.2 m h1 (by omega)


def c0 : PLift (allOk 0 20000 = true) := ⟨by decide +kernel⟩
def c1 : PLift (allOk 20000 20000 = true) := ⟨by decide +kernel⟩
def c2 : PLift (allOk 40000 20000 = true) := ⟨by decide +kernel⟩
def c3 : PLift (allOk 60000 20000 = true) := ⟨by decide +kernel⟩
def c4 : PLift (allOk 80000 20000 = true) := ⟨by decide +kernel⟩
def c5 : PLift (allOk 100000 20000 = true) := ⟨by decide +kernel⟩
def c6 : PLift (allOk 120000 20000 = true) := ⟨by decide +kernel⟩
def c7 : PLift (allOk 140000 20000 = true) := ⟨by decide +kernel⟩
def c8 : PLift (allOk 160000 20000 = true) := ⟨by decide +kernel⟩
def c9 : PLift (allOk 180000 20000 = true) := ⟨by decide +kernel⟩
def c10 : PLift (allOk 200000 20000 = true) := ⟨by decide +kernel⟩
def c11 : PLift (allOk 220000 20000 = true) := ⟨by decide +kernel⟩
def c12 : PLift (allOk 240000 20000 = true) := ⟨by decide +kernel⟩
def c13 : PLift (allOk 260000 20000 = true) := ⟨by decide +kernel⟩
def c14 : PLift (allOk 280000 20000 = true) := ⟨by decide +kernel⟩
def c15 : PLift (allOk 300000 20000 = true) := ⟨by decide +kernel⟩
def c16 : PLift (allOk 320000 20000 = true) := ⟨by decide +kernel⟩
def c17 : PLift (allOk 340000 20000 = true) := ⟨by decide +kernel⟩
def c18 : PLift (allOk 360000 20000 = true) := ⟨by decide +kernel⟩
def c19 : PLift (allOk 380000 20000 = true) := ⟨by decide +kernel⟩
def c20 : PLift (allOk 400000 20000 = true) := ⟨by decide +kernel⟩
def c21 : PLift (allOk 420000 20000 = true) := ⟨by decide +kernel⟩
def c22 : PLift (allOk 440000 20000 = true) := ⟨by decide +kernel⟩
def c23 : PLift (allOk 460000 20000 = true) := ⟨by decide +kernel⟩
def c24 : PLift (allOk 480000 20000 = true) := ⟨by decide +kernel⟩
def c25 : PLift (allOk 500000 20000 = true) := ⟨by decide +kernel⟩
def c26 : PLift (allOk 520000 20000 = true) := ⟨by decide +kernel⟩
def c27 : PLift (allOk 540000 20000 = true) := ⟨by decide +kernel⟩
def c28 : PLift (allOk 560000 20000 = true) := ⟨by decide +kernel⟩
def c29 : PLift (allOk 580000 20000 = true) := ⟨by decide +kernel⟩
def c30 : PLift (allOk 600000 20000 = true) := ⟨by decide +kernel⟩
def c31 : PLift (allOk 620000 20000 = true) := ⟨by decide +kernel⟩
def c32 : PLift (allOk 640000 20000 = true) := ⟨by decide +kernel⟩
def c33 : PLift (allOk 660000 20000 = true) := ⟨by decide +kernel⟩
def c34 : PLift (allOk 680000 20000 = true) := ⟨by decide +kernel⟩
def c35 : PLift (allOk 700000 20000 = true) := ⟨by decide +kernel⟩
def c36 : PLift (allOk 720000 20000 = true) := ⟨by decide +kernel⟩
def c37 : PLift (allOk 740000 20000 = true) := ⟨by decide +kernel⟩
def c38 : PLift (allOk 760000 20000 = true) := ⟨by decide +kernel⟩
def c39 : PLift (allOk 780000 20000 = true) := ⟨by decide +kernel⟩
def c40 : PLift (allOk 800000 20000 = true) := ⟨by decide +kernel⟩
def c41 : PLift (allOk 820000 20000 = true) := ⟨by decide +kernel⟩
def c42 : PLift (allOk 840000 20000 = true) := ⟨by decide +kernel⟩
def c43 : PLift (allOk 860000 20000 = true) := ⟨by decide +kernel⟩
def c44 : PLift (allOk 880000 20000 = true) := ⟨by decide +kernel⟩
def c45 : PLift (allOk 900000 20000 = true) := ⟨by decide +kernel⟩
def c46 : PLift (allOk 920000 20000 = true) := ⟨by decide +kernel⟩
def c47 : PLift (allOk 940000 20000 = true) := ⟨by decide +kernel⟩
def c48 : PLift (allOk 960000 20000 = true) := ⟨by decide +kernel⟩
def c49 : PLift (allOk 980000 20000 = true) := ⟨by decide +kernel⟩
def c50 : PLift (allOk 1000000 20000 = true) := ⟨by decide +kernel⟩
def c51 : PLift (allOk 1020000 20000 = true) := ⟨by decide +kernel⟩
def c52 : PLift (allOk 1040000 20000 = true) := ⟨by decide +kernel⟩
def c53 : PLift (allOk 1060000 20000 = true) := ⟨by decide +kernel⟩
def c54 : PLift (allOk 1080000 20000 = true) := ⟨by decide +kernel⟩
def c55 : PLift (allOk 1100000 20000 = true) := ⟨by decide +kernel⟩
def c56 : PLift (allOk 1120000 20000 = true) := ⟨by decide +kernel⟩
def c57 : PLift (allOk 1140000 20000 = true) := ⟨by decide +kernel⟩
def c58 : PLift (allOk 1160000 20000 = true) := ⟨by decide +kernel⟩
def c59 : PLift (allOk 1180000 20000 = true) := ⟨by decide +kernel⟩
def c60 : PLift (allOk 1200000 20000 = true) := ⟨by decide +kernel⟩
def c61 : PLift (allOk 1220000 20000 = true) := ⟨by decide +kernel⟩
def c62 : PLift (allOk 1240000 10000 = true) := ⟨by decide +kernel⟩

theorem all_m (m : ℕ) (hm : m < 1250000) : ok (8 * m + 5) = true := by
  by_cases h0 : m < 20000
  · exact allOk_sound 0 20000 c0.down m (by omega) (by omega)
  replace h0 : 20000 ≤ m := by omega
  by_cases h1 : m < 40000
  · exact allOk_sound 20000 20000 c1.down m (by omega) (by omega)
  replace h1 : 40000 ≤ m := by omega
  clear h0
  by_cases h2 : m < 60000
  · exact allOk_sound 40000 20000 c2.down m (by omega) (by omega)
  replace h2 : 60000 ≤ m := by omega
  clear h1
  by_cases h3 : m < 80000
  · exact allOk_sound 60000 20000 c3.down m (by omega) (by omega)
  replace h3 : 80000 ≤ m := by omega
  clear h2
  by_cases h4 : m < 100000
  · exact allOk_sound 80000 20000 c4.down m (by omega) (by omega)
  replace h4 : 100000 ≤ m := by omega
  clear h3
  by_cases h5 : m < 120000
  · exact allOk_sound 100000 20000 c5.down m (by omega) (by omega)
  replace h5 : 120000 ≤ m := by omega
  clear h4
  by_cases h6 : m < 140000
  · exact allOk_sound 120000 20000 c6.down m (by omega) (by omega)
  replace h6 : 140000 ≤ m := by omega
  clear h5
  by_cases h7 : m < 160000
  · exact allOk_sound 140000 20000 c7.down m (by omega) (by omega)
  replace h7 : 160000 ≤ m := by omega
  clear h6
  by_cases h8 : m < 180000
  · exact allOk_sound 160000 20000 c8.down m (by omega) (by omega)
  replace h8 : 180000 ≤ m := by omega
  clear h7
  by_cases h9 : m < 200000
  · exact allOk_sound 180000 20000 c9.down m (by omega) (by omega)
  replace h9 : 200000 ≤ m := by omega
  clear h8
  by_cases h10 : m < 220000
  · exact allOk_sound 200000 20000 c10.down m (by omega) (by omega)
  replace h10 : 220000 ≤ m := by omega
  clear h9
  by_cases h11 : m < 240000
  · exact allOk_sound 220000 20000 c11.down m (by omega) (by omega)
  replace h11 : 240000 ≤ m := by omega
  clear h10
  by_cases h12 : m < 260000
  · exact allOk_sound 240000 20000 c12.down m (by omega) (by omega)
  replace h12 : 260000 ≤ m := by omega
  clear h11
  by_cases h13 : m < 280000
  · exact allOk_sound 260000 20000 c13.down m (by omega) (by omega)
  replace h13 : 280000 ≤ m := by omega
  clear h12
  by_cases h14 : m < 300000
  · exact allOk_sound 280000 20000 c14.down m (by omega) (by omega)
  replace h14 : 300000 ≤ m := by omega
  clear h13
  by_cases h15 : m < 320000
  · exact allOk_sound 300000 20000 c15.down m (by omega) (by omega)
  replace h15 : 320000 ≤ m := by omega
  clear h14
  by_cases h16 : m < 340000
  · exact allOk_sound 320000 20000 c16.down m (by omega) (by omega)
  replace h16 : 340000 ≤ m := by omega
  clear h15
  by_cases h17 : m < 360000
  · exact allOk_sound 340000 20000 c17.down m (by omega) (by omega)
  replace h17 : 360000 ≤ m := by omega
  clear h16
  by_cases h18 : m < 380000
  · exact allOk_sound 360000 20000 c18.down m (by omega) (by omega)
  replace h18 : 380000 ≤ m := by omega
  clear h17
  by_cases h19 : m < 400000
  · exact allOk_sound 380000 20000 c19.down m (by omega) (by omega)
  replace h19 : 400000 ≤ m := by omega
  clear h18
  by_cases h20 : m < 420000
  · exact allOk_sound 400000 20000 c20.down m (by omega) (by omega)
  replace h20 : 420000 ≤ m := by omega
  clear h19
  by_cases h21 : m < 440000
  · exact allOk_sound 420000 20000 c21.down m (by omega) (by omega)
  replace h21 : 440000 ≤ m := by omega
  clear h20
  by_cases h22 : m < 460000
  · exact allOk_sound 440000 20000 c22.down m (by omega) (by omega)
  replace h22 : 460000 ≤ m := by omega
  clear h21
  by_cases h23 : m < 480000
  · exact allOk_sound 460000 20000 c23.down m (by omega) (by omega)
  replace h23 : 480000 ≤ m := by omega
  clear h22
  by_cases h24 : m < 500000
  · exact allOk_sound 480000 20000 c24.down m (by omega) (by omega)
  replace h24 : 500000 ≤ m := by omega
  clear h23
  by_cases h25 : m < 520000
  · exact allOk_sound 500000 20000 c25.down m (by omega) (by omega)
  replace h25 : 520000 ≤ m := by omega
  clear h24
  by_cases h26 : m < 540000
  · exact allOk_sound 520000 20000 c26.down m (by omega) (by omega)
  replace h26 : 540000 ≤ m := by omega
  clear h25
  by_cases h27 : m < 560000
  · exact allOk_sound 540000 20000 c27.down m (by omega) (by omega)
  replace h27 : 560000 ≤ m := by omega
  clear h26
  by_cases h28 : m < 580000
  · exact allOk_sound 560000 20000 c28.down m (by omega) (by omega)
  replace h28 : 580000 ≤ m := by omega
  clear h27
  by_cases h29 : m < 600000
  · exact allOk_sound 580000 20000 c29.down m (by omega) (by omega)
  replace h29 : 600000 ≤ m := by omega
  clear h28
  by_cases h30 : m < 620000
  · exact allOk_sound 600000 20000 c30.down m (by omega) (by omega)
  replace h30 : 620000 ≤ m := by omega
  clear h29
  by_cases h31 : m < 640000
  · exact allOk_sound 620000 20000 c31.down m (by omega) (by omega)
  replace h31 : 640000 ≤ m := by omega
  clear h30
  by_cases h32 : m < 660000
  · exact allOk_sound 640000 20000 c32.down m (by omega) (by omega)
  replace h32 : 660000 ≤ m := by omega
  clear h31
  by_cases h33 : m < 680000
  · exact allOk_sound 660000 20000 c33.down m (by omega) (by omega)
  replace h33 : 680000 ≤ m := by omega
  clear h32
  by_cases h34 : m < 700000
  · exact allOk_sound 680000 20000 c34.down m (by omega) (by omega)
  replace h34 : 700000 ≤ m := by omega
  clear h33
  by_cases h35 : m < 720000
  · exact allOk_sound 700000 20000 c35.down m (by omega) (by omega)
  replace h35 : 720000 ≤ m := by omega
  clear h34
  by_cases h36 : m < 740000
  · exact allOk_sound 720000 20000 c36.down m (by omega) (by omega)
  replace h36 : 740000 ≤ m := by omega
  clear h35
  by_cases h37 : m < 760000
  · exact allOk_sound 740000 20000 c37.down m (by omega) (by omega)
  replace h37 : 760000 ≤ m := by omega
  clear h36
  by_cases h38 : m < 780000
  · exact allOk_sound 760000 20000 c38.down m (by omega) (by omega)
  replace h38 : 780000 ≤ m := by omega
  clear h37
  by_cases h39 : m < 800000
  · exact allOk_sound 780000 20000 c39.down m (by omega) (by omega)
  replace h39 : 800000 ≤ m := by omega
  clear h38
  by_cases h40 : m < 820000
  · exact allOk_sound 800000 20000 c40.down m (by omega) (by omega)
  replace h40 : 820000 ≤ m := by omega
  clear h39
  by_cases h41 : m < 840000
  · exact allOk_sound 820000 20000 c41.down m (by omega) (by omega)
  replace h41 : 840000 ≤ m := by omega
  clear h40
  by_cases h42 : m < 860000
  · exact allOk_sound 840000 20000 c42.down m (by omega) (by omega)
  replace h42 : 860000 ≤ m := by omega
  clear h41
  by_cases h43 : m < 880000
  · exact allOk_sound 860000 20000 c43.down m (by omega) (by omega)
  replace h43 : 880000 ≤ m := by omega
  clear h42
  by_cases h44 : m < 900000
  · exact allOk_sound 880000 20000 c44.down m (by omega) (by omega)
  replace h44 : 900000 ≤ m := by omega
  clear h43
  by_cases h45 : m < 920000
  · exact allOk_sound 900000 20000 c45.down m (by omega) (by omega)
  replace h45 : 920000 ≤ m := by omega
  clear h44
  by_cases h46 : m < 940000
  · exact allOk_sound 920000 20000 c46.down m (by omega) (by omega)
  replace h46 : 940000 ≤ m := by omega
  clear h45
  by_cases h47 : m < 960000
  · exact allOk_sound 940000 20000 c47.down m (by omega) (by omega)
  replace h47 : 960000 ≤ m := by omega
  clear h46
  by_cases h48 : m < 980000
  · exact allOk_sound 960000 20000 c48.down m (by omega) (by omega)
  replace h48 : 980000 ≤ m := by omega
  clear h47
  by_cases h49 : m < 1000000
  · exact allOk_sound 980000 20000 c49.down m (by omega) (by omega)
  replace h49 : 1000000 ≤ m := by omega
  clear h48
  by_cases h50 : m < 1020000
  · exact allOk_sound 1000000 20000 c50.down m (by omega) (by omega)
  replace h50 : 1020000 ≤ m := by omega
  clear h49
  by_cases h51 : m < 1040000
  · exact allOk_sound 1020000 20000 c51.down m (by omega) (by omega)
  replace h51 : 1040000 ≤ m := by omega
  clear h50
  by_cases h52 : m < 1060000
  · exact allOk_sound 1040000 20000 c52.down m (by omega) (by omega)
  replace h52 : 1060000 ≤ m := by omega
  clear h51
  by_cases h53 : m < 1080000
  · exact allOk_sound 1060000 20000 c53.down m (by omega) (by omega)
  replace h53 : 1080000 ≤ m := by omega
  clear h52
  by_cases h54 : m < 1100000
  · exact allOk_sound 1080000 20000 c54.down m (by omega) (by omega)
  replace h54 : 1100000 ≤ m := by omega
  clear h53
  by_cases h55 : m < 1120000
  · exact allOk_sound 1100000 20000 c55.down m (by omega) (by omega)
  replace h55 : 1120000 ≤ m := by omega
  clear h54
  by_cases h56 : m < 1140000
  · exact allOk_sound 1120000 20000 c56.down m (by omega) (by omega)
  replace h56 : 1140000 ≤ m := by omega
  clear h55
  by_cases h57 : m < 1160000
  · exact allOk_sound 1140000 20000 c57.down m (by omega) (by omega)
  replace h57 : 1160000 ≤ m := by omega
  clear h56
  by_cases h58 : m < 1180000
  · exact allOk_sound 1160000 20000 c58.down m (by omega) (by omega)
  replace h58 : 1180000 ≤ m := by omega
  clear h57
  by_cases h59 : m < 1200000
  · exact allOk_sound 1180000 20000 c59.down m (by omega) (by omega)
  replace h59 : 1200000 ≤ m := by omega
  clear h58
  by_cases h60 : m < 1220000
  · exact allOk_sound 1200000 20000 c60.down m (by omega) (by omega)
  replace h60 : 1220000 ≤ m := by omega
  clear h59
  by_cases h61 : m < 1240000
  · exact allOk_sound 1220000 20000 c61.down m (by omega) (by omega)
  replace h61 : 1240000 ≤ m := by omega
  clear h60
  exact allOk_sound 1240000 10000 c62.down m (by omega) (by omega)

end E11Fin

theorem OMA.solution : OMA.R_Erdos11_erdos_11_variants_two_pow_two_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos11_erdos_11_variants_two_pow_two_R1_H2_R1.H1
  intro n hn hlt
  have hn7 : n < 10000000 := by
    have e : (10 : ℕ) ^ 7 = 10000000 := by norm_num
    omega
  have h := E11Fin.all_m (n / 8) (by omega)
  have e : 8 * (n / 8) + 5 = n := by omega
  rw [e] at h
  exact E11Fin.ok_sound hn7 h
