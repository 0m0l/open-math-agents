import OMAReductions.R_oeis_a002110_R2

/-!
# Certified elimination (`0 ≤ n ≤ 2`), concrete `n = 3` reduction, and parity split (`4 ≤ n`) for `oeis-a002110.R2.H2`

Strengthens `OMA.R_oeis_a002110_R2.H2`:
1. **Unconditional `2 ∈ s`, `Even d`, `Odd p`**: proved for all `n : ℕ` (if `2 ∉ s` then `d` is odd
   and `3 ≤ d`, forcing either `p = 2, d = 3` where `3` is strictly between `2` and `5`, or `p + d` even `> 2`).
2. **Unconditional elimination of `0 ≤ n ≤ 2`**:
   * `n = 0`: `2 ∈ s` forces `d = 2 < 3`, immediate contradiction.
   * `n = 1`: reduces to `d = 10`, discharged via `u = 23` and `p ≤ 23` exhaustion.
   * `n = 2`: reduces to `d = 42`, discharged via `u = 18869` (`u + 30 = 18899`) and our certified
     prime chain + 15 composite-gap witnesses below `18869` (since any gap of length `42` below `18869`
     has `gcd(a + 1, b + 1) < 30`, contradicting `42 ∣ gcd(a + 1, b + 1)`).
3. **Explicit `n = 3` reduction (`H1`) and parity split (`4 ≤ n`, `H2` / `H3`)**:
   * `H1`: narrows `n = 3` to the two explicit sets `{2, 3, 5, 11}` (`d = 330`) and `{2, 3, 5, 13}`
     (`d = 390`) with `P = 210` and `2 * d ≤ p + 1` (ruling out `p = 329 = 7 * 47` and `p + d = 779 = 19 * 41`).
   * `H2` / `H3`: `4 ≤ n` split into `Even n` and `Odd n`, attaching `2 ∈ s`, `Even d`, `Odd p`, `d ∣ p + d + 1`.
-/

namespace OMA.R_oeis_a002110_R2_H2_R1

open OMA.S_oeis_a002110

-- 1. Verified primality certificate up to 18899 (< 138^2)

private def primesLt138 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137]

private lemma tiny_primes_lt_13 : ∀ d : Fin 13, Nat.Prime d.val →
    d.val ∈ ([2, 3, 5, 7, 11] : List ℕ) := by
  decide +kernel

private lemma primesLt138_ok : ∀ q ∈ primesLt138, Nat.Prime q := by
  intro q hq
  have hchk : primesLt138.all (fun n =>
      2 ≤ n && n < 138 && ([2, 3, 5, 7, 11] : List ℕ).all (fun d => n ≤ d || n % d != 0)) = true := by
    decide +kernel
  rw [List.all_eq_true] at hchk
  have hok := hchk q hq
  simp only [Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq, bne_iff_ne] at hok
  obtain ⟨⟨hq2, hq138⟩, hdivs⟩ := hok
  by_contra hnp
  have hmp : q.minFac.Prime := Nat.minFac_prime (by omega)
  have hmd : q.minFac ∣ q := Nat.minFac_dvd q
  have hms : q.minFac * q.minFac ≤ q := by simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
  have hm13 : q.minFac < 13 := by nlinarith
  have hmm := tiny_primes_lt_13 ⟨q.minFac, hm13⟩ hmp
  rcases hdivs q.minFac hmm with hle | hne
  · have := Nat.minFac_le (by omega : 0 < q)
    have : q.minFac = q := by omega
    exact hnp (this ▸ hmp)
  · exact hne (Nat.mod_eq_zero_of_dvd hmd)

private lemma prime_of_le_18899 (q : ℕ) (hq2 : 2 ≤ q) (hqle : q ≤ 18899)
    (hchk : (q ∈ primesLt138 || primesLt138.all (fun d => q % d != 0)) = true) : Nat.Prime q := by
  simp only [Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq, bne_iff_ne] at hchk
  rcases hchk with hmem | hdivs
  · exact primesLt138_ok q hmem
  · by_contra hnp
    have hmp : q.minFac.Prime := Nat.minFac_prime (by omega)
    have hmd : q.minFac ∣ q := Nat.minFac_dvd q
    have hms : q.minFac * q.minFac ≤ q := by simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
    have hm138 : q.minFac < 138 := by nlinarith
    have hcomp : (List.range 138).all (fun d =>
        d < 2 || d ∈ primesLt138 || ([2, 3, 5, 7, 11] : List ℕ).any (fun r => 2 ≤ r && r < d && d % r == 0)) = true := by
      decide +kernel
    rw [List.all_eq_true] at hcomp
    have hc := hcomp q.minFac (List.mem_range.mpr hm138)
    simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    rcases hc with (h2 | hmem) | ⟨r, _, ⟨hr2, hrlt⟩, hrmod⟩
    · exact absurd hmp.two_le (by omega)
    · exact hdivs q.minFac hmem (Nat.mod_eq_zero_of_dvd hmd)
    · exfalso
      rcases hmp.eq_one_or_self_of_dvd r (Nat.dvd_of_mod_eq_zero hrmod) with rfl | rfl <;> omega

-- 2. Certified aligned-gap witnesses and prime chain below 18869

private lemma composite_gap_of_witnesses (p gap : ℕ) (ws : List ℕ)
    (hlen : ws.length = gap - 1)
    (hchk : (List.zipWith (fun d q => 1 < q && q < p + d && (p + d) % q == 0)
      (List.range' 1 (gap - 1)) ws).all id = true) :
    ∀ r : ℕ, p < r → r < p + gap → ¬ r.Prime := by
  intro r hpr hrq hrp
  have hi : r - p - 1 < gap - 1 := by omega
  have h1 : r - p - 1 < (List.range' 1 (gap - 1)).length := by simp [hi]
  have h2 : r - p - 1 < ws.length := by omega
  rw [List.all_eq_true] at hchk
  have hmem : (1 < ws[r - p - 1] && ws[r - p - 1] < p + (1 + (r - p - 1)) &&
      (p + (1 + (r - p - 1))) % ws[r - p - 1] == 0) ∈
      List.zipWith (fun d q => 1 < q && q < p + d && (p + d) % q == 0)
        (List.range' 1 (gap - 1)) ws := by
    rw [List.mem_iff_getElem]
    exact ⟨r - p - 1, by simp [hi, h2], by simp only [List.getElem_zipWith, List.getElem_range', one_mul]⟩
  have hrow := hchk _ hmem
  simp only [id_eq, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hrow
  obtain ⟨⟨hq1, hqlt⟩, hmod⟩ := hrow
  have heq : p + (1 + (r - p - 1)) = r := by omega
  rw [heq] at hqlt hmod
  rcases hrp.eq_one_or_self_of_dvd _ (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega

private lemma prime_18869 : Nat.Prime 18869 :=
  prime_of_le_18899 18869 (by decide) (by decide) (by decide +kernel)

private lemma prime_18899 : Nat.Prime 18899 :=
  prime_of_le_18899 18899 (by decide) (by decide) (by decide +kernel)

private lemma aligned_30_18869 :
    (30 ∣ 18869 + 1) ∧ Nat.Prime 18869 ∧ Nat.Prime (18869 + 30) ∧
      ∀ r : ℕ, 18869 < r → r < 18869 + 30 → ¬ r.Prime :=
  ⟨by decide, prime_18869, prime_18899,
    composite_gap_of_witnesses 18869 30 [2, 113, 2, 3, 2, 5, 2, 43, 2, 3, 2, 79, 2, 23, 2, 3, 2, 11, 2, 13, 2, 3, 2, 7, 2, 5, 2, 3, 2] (by decide) (by decide +kernel)⟩

private lemma aligned_6_23 :
    (6 ∣ 23 + 1) ∧ Nat.Prime 23 ∧ Nat.Prime (23 + 6) ∧
      ∀ r : ℕ, 23 < r → r < 23 + 6 → ¬ r.Prime :=
  ⟨by decide, by decide, by decide, fun r h1 h2 => by interval_cases r <;> decide⟩

private def bigGaps : List (ℕ × ℕ × List ℕ) :=
  [
    (1327, 1361, [2, 3, 2, 11, 2, 31, 2, 3, 2, 7, 2, 13, 2, 3, 2, 17, 2, 5, 2, 3, 2, 19, 2, 7, 2, 3, 2, 5, 2, 23, 2, 3, 2]),
    (5591, 5623, [2, 7, 2, 3, 2, 29, 2, 11, 2, 3, 2, 13, 2, 5, 2, 3, 2, 71, 2, 31, 2, 3, 2, 5, 2, 41, 2, 3, 2, 7, 2]),
    (8467, 8501, [2, 3, 2, 43, 2, 37, 2, 3, 2, 7, 2, 61, 2, 3, 2, 17, 2, 5, 2, 3, 2, 13, 2, 7, 2, 3, 2, 5, 2, 29, 2, 3, 2]),
    (9551, 9587, [2, 41, 2, 3, 2, 19, 2, 11, 2, 3, 2, 73, 2, 5, 2, 3, 2, 7, 2, 17, 2, 3, 2, 5, 2, 61, 2, 3, 2, 11, 2, 7, 2, 3, 2]),
    (9973, 10007, [2, 3, 2, 11, 2, 17, 2, 3, 2, 67, 2, 5, 2, 3, 2, 7, 2, 97, 2, 3, 2, 5, 2, 13, 2, 3, 2, 73, 2, 7, 2, 3, 2]),
    (10799, 10831, [2, 7, 2, 3, 2, 5, 2, 101, 2, 3, 2, 19, 2, 11, 2, 3, 2, 29, 2, 31, 2, 3, 2, 79, 2, 5, 2, 3, 2, 7, 2]),
    (11743, 11777, [2, 3, 2, 17, 2, 31, 2, 3, 2, 7, 2, 5, 2, 3, 2, 11, 2, 19, 2, 3, 2, 5, 2, 7, 2, 3, 2, 79, 2, 61, 2, 3, 2]),
    (12163, 12197, [2, 3, 2, 23, 2, 43, 2, 3, 2, 7, 2, 5, 2, 3, 2, 19, 2, 13, 2, 3, 2, 5, 2, 7, 2, 3, 2, 73, 2, 89, 2, 3, 2]),
    (12853, 12889, [2, 3, 2, 13, 2, 7, 2, 3, 2, 19, 2, 5, 2, 3, 2, 17, 2, 61, 2, 3, 2, 5, 2, 79, 2, 3, 2, 11, 2, 13, 2, 3, 2, 7, 2]),
    (14107, 14143, [2, 3, 2, 103, 2, 11, 2, 3, 2, 19, 2, 7, 2, 3, 2, 29, 2, 5, 2, 3, 2, 71, 2, 13, 2, 3, 2, 5, 2, 67, 2, 3, 2, 79, 2]),
    (15683, 15727, [2, 5, 2, 3, 2, 29, 2, 13, 2, 3, 2, 5, 2, 11, 2, 3, 2, 7, 2, 41, 2, 3, 2, 113, 2, 23, 2, 3, 2, 19, 2, 5, 2, 3, 2, 11, 2, 79, 2, 3, 2, 5, 2]),
    (15823, 15859, [2, 3, 2, 7, 2, 11, 2, 3, 2, 71, 2, 5, 2, 3, 2, 47, 2, 7, 2, 3, 2, 5, 2, 13, 2, 3, 2, 11, 2, 83, 2, 3, 2, 101, 2]),
    (16141, 16183, [2, 3, 2, 5, 2, 67, 2, 3, 2, 31, 2, 29, 2, 3, 2, 107, 2, 11, 2, 3, 2, 7, 2, 5, 2, 3, 2, 19, 2, 103, 2, 3, 2, 5, 2, 7, 2, 3, 2, 11, 2]),
    (17257, 17291, [2, 3, 2, 41, 2, 61, 2, 3, 2, 31, 2, 7, 2, 3, 2, 23, 2, 5, 2, 3, 2, 37, 2, 11, 2, 3, 2, 5, 2, 59, 2, 3, 2]),
    (18803, 18839, [2, 5, 2, 3, 2, 7, 2, 13, 2, 3, 2, 5, 2, 31, 2, 3, 2, 11, 2, 7, 2, 3, 2, 67, 2, 19, 2, 3, 2, 37, 2, 5, 2, 3, 2])
  ]

private lemma bigGaps_chk :
    bigGaps.all (fun g =>
      g.1 < g.2.1 && 30 < g.2.1 - g.1 && Nat.gcd (g.1 + 1) (g.2.1 + 1) < 30 &&
      g.2.2.length == g.2.1 - g.1 - 1 &&
      (List.zipWith (fun d q => 1 < q && q < g.1 + d && (g.1 + d) % q == 0)
        (List.range' 1 (g.2.1 - g.1 - 1)) g.2.2).all id) = true := by
  decide +kernel

private lemma bigGap_props {g : ℕ × ℕ × List ℕ} (hg : g ∈ bigGaps) :
    g.1 < g.2.1 ∧ 30 < g.2.1 - g.1 ∧ Nat.gcd (g.1 + 1) (g.2.1 + 1) < 30 ∧
      ∀ r : ℕ, g.1 < r → r < g.2.1 → ¬ r.Prime := by
  have hall := bigGaps_chk
  rw [List.all_eq_true] at hall
  have hok := hall g hg
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨hlt, hgap⟩, hgcd⟩, hlen⟩, hcomp⟩ := hok
  refine ⟨hlt, hgap, hgcd, fun r hr1 hr2 => ?_⟩
  have hr2' : r < g.1 + (g.2.1 - g.1) := by omega
  exact composite_gap_of_witnesses g.1 (g.2.1 - g.1) g.2.2 hlen hcomp r hr1 hr2'

private def thinnedTail : List ℕ :=
  [
    31, 61, 89, 113, 139, 167, 197, 227, 257, 283, 313, 337, 367, 397, 421, 449,
    479, 509, 523, 547, 577, 607, 631, 661, 691, 719, 743, 773, 797, 827, 857, 887,
    911, 941, 971, 997, 1021, 1051, 1069, 1097, 1123, 1153, 1181, 1201, 1231, 1259, 1289, 1319,
    1327, 1361, 1381, 1409, 1439, 1459, 1489, 1511, 1531, 1559, 1583, 1613, 1637, 1667, 1697, 1723,
    1753, 1783, 1811, 1831, 1861, 1889, 1913, 1933, 1951, 1979, 2003, 2029, 2053, 2083, 2113, 2143,
    2161, 2179, 2207, 2237, 2267, 2297, 2311, 2341, 2371, 2399, 2423, 2447, 2477, 2503, 2531, 2557,
    2579, 2609, 2633, 2663, 2693, 2719, 2749, 2777, 2803, 2833, 2861, 2887, 2917, 2939, 2969, 2999,
    3023, 3049, 3079, 3109, 3137, 3167, 3191, 3221, 3251, 3271, 3301, 3331, 3361, 3391, 3413, 3433,
    3463, 3491, 3517, 3547, 3571, 3593, 3623, 3643, 3673, 3701, 3727, 3739, 3769, 3797, 3823, 3853,
    3881, 3911, 3931, 3947, 3967, 3989, 4019, 4049, 4079, 4099, 4129, 4159, 4177, 4201, 4231, 4261,
    4289, 4297, 4327, 4357, 4373, 4397, 4423, 4451, 4481, 4507, 4523, 4549, 4567, 4597, 4621, 4651,
    4679, 4703, 4733, 4759, 4789, 4817, 4831, 4861, 4889, 4919, 4943, 4973, 5003, 5023, 5051, 5081,
    5107, 5119, 5147, 5171, 5197, 5227, 5237, 5261, 5281, 5309, 5333, 5351, 5381, 5407, 5437, 5449,
    5479, 5507, 5531, 5557, 5581, 5591, 5623, 5653, 5683, 5711, 5741, 5749, 5779, 5807, 5827, 5857,
    5881, 5903, 5927, 5953, 5981, 6011, 6037, 6067, 6091, 6121, 6151, 6173, 6203, 6229, 6257, 6287,
    6317, 6343, 6373, 6397, 6427, 6451, 6481, 6491, 6521, 6551, 6581, 6607, 6637, 6661, 6691, 6719,
    6737, 6763, 6793, 6823, 6841, 6871, 6899, 6917, 6947, 6977, 7001, 7027, 7057, 7079, 7109, 7129,
    7159, 7187, 7213, 7243, 7253, 7283, 7309, 7333, 7351, 7369, 7393, 7417, 7433, 7459, 7489, 7517,
    7547, 7577, 7607, 7621, 7649, 7673, 7703, 7727, 7757, 7759, 7789, 7817, 7841, 7867, 7883, 7907,
    7937, 7963, 7993, 8017, 8039, 8069, 8093, 8123, 8147, 8171, 8191, 8221, 8243, 8273, 8297, 8317,
    8329, 8353, 8377, 8389, 8419, 8447, 8467, 8501, 8527, 8543, 8573, 8599, 8629, 8647, 8677, 8707,
    8737, 8761, 8783, 8807, 8837, 8867, 8893, 8923, 8951, 8971, 9001, 9029, 9059, 9067, 9091, 9109,
    9137, 9161, 9187, 9209, 9239, 9257, 9283, 9311, 9341, 9371, 9397, 9421, 9439, 9467, 9497, 9521,
    9551, 9587, 9613, 9643, 9661, 9689, 9719, 9749, 9769, 9791, 9817, 9839, 9859, 9887, 9907, 9931,
    9949, 9973, 10007, 10037, 10067, 10093, 10111, 10141, 10169, 10193, 10223, 10253, 10273, 10303, 10333, 10357,
    10369, 10399, 10429, 10459, 10487, 10513, 10531, 10559, 10589, 10613, 10639, 10667, 10691, 10711, 10739, 10753,
    10781, 10799, 10831, 10861, 10891, 10909, 10939, 10957, 10987, 11003, 11027, 11057, 11087, 11117, 11131, 11161,
    11177, 11197, 11213, 11243, 11273, 11299, 11329, 11353, 11383, 11411, 11437, 11467, 11497, 11527, 11551, 11579,
    11597, 11621, 11633, 11657, 11681, 11701, 11731, 11743, 11777, 11807, 11833, 11863, 11887, 11909, 11939, 11969,
    11987, 12011, 12041, 12071, 12101, 12119, 12149, 12163, 12197, 12227, 12253, 12281, 12301, 12329, 12347, 12377,
    12401, 12421, 12451, 12479, 12503, 12527, 12553, 12583, 12613, 12641, 12671, 12697, 12721, 12743, 12763, 12791,
    12821, 12841, 12853, 12889, 12919, 12941, 12967, 12983, 13009, 13037, 13063, 13093, 13121, 13151, 13177, 13187,
    13217, 13241, 13267, 13297, 13327, 13339, 13367, 13397, 13421, 13451, 13477, 13499, 13523, 13553, 13577, 13597,
    13627, 13649, 13679, 13709, 13729, 13759, 13789, 13807, 13831, 13859, 13883, 13913, 13933, 13963, 13967, 13997,
    14011, 14033, 14057, 14087, 14107, 14143, 14173, 14197, 14221, 14251, 14281, 14303, 14327, 14347, 14369, 14389,
    14419, 14449, 14479, 14503, 14533, 14563, 14593, 14621, 14639, 14669, 14699, 14723, 14753, 14783, 14813, 14843,
    14869, 14897, 14923, 14951, 14969, 14983, 15013, 15031, 15061, 15091, 15121, 15149, 15173, 15199, 15227, 15241,
    15271, 15299, 15329, 15359, 15383, 15413, 15443, 15473, 15497, 15527, 15551, 15581, 15607, 15629, 15649, 15679,
    15683, 15727, 15749, 15773, 15803, 15823, 15859, 15889, 15919, 15937, 15959, 15973, 16001, 16007, 16033, 16063,
    16091, 16111, 16141, 16183, 16193, 16223, 16253, 16273, 16301, 16319, 16349, 16369, 16381, 16411, 16433, 16453,
    16481, 16493, 16519, 16547, 16573, 16603, 16633, 16661, 16691, 16703, 16729, 16759, 16787, 16811, 16831, 16843,
    16871, 16901, 16931, 16943, 16963, 16993, 17021, 17047, 17077, 17107, 17137, 17167, 17191, 17209, 17239, 17257,
    17291, 17321, 17351, 17377, 17401, 17431, 17449, 17477, 17497, 17519, 17539, 17569, 17599, 17627, 17657, 17683,
    17713, 17737, 17761, 17791, 17807, 17837, 17863, 17891, 17921, 17939, 17959, 17989, 18013, 18043, 18061, 18089,
    18119, 18149, 18169, 18199, 18229, 18257, 18287, 18313, 18341, 18371, 18401, 18427, 18457, 18481, 18503, 18523,
    18553, 18583, 18593, 18617, 18637, 18661, 18691, 18719, 18749, 18773, 18803, 18839, 18869
  ]

private def thinnedPrimes : List ℕ := 2 :: thinnedTail

private lemma thinnedPrimes_prime : ∀ q ∈ thinnedPrimes, Nat.Prime q := by
  intro q hq
  have hchk : thinnedPrimes.all (fun n =>
      2 ≤ n && n ≤ 18899 && (n ∈ primesLt138 || primesLt138.all (fun d => n % d != 0))) = true := by
    decide +kernel
  rw [List.all_eq_true] at hchk
  have hok := hchk q hq
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  exact prime_of_le_18899 q hok.1.1 hok.1.2 hok.2

private def chainOkAux : ℕ → List ℕ → Bool
  | _, [] => true
  | a, b :: rest =>
      if a < b && (b ≤ a + 30 || bigGaps.any (fun g => g.1 == a && g.2.1 == b)) then
        chainOkAux b rest
      else false

private lemma thinnedPrimes_chain : chainOkAux 2 thinnedTail = true := by
  decide +kernel

private lemma thinnedPrimes_last :
    (2 :: thinnedTail).getLast (List.cons_ne_nil _ _) = 18869 := by
  decide +kernel

private lemma exists_step_of_chainOk (a0 : ℕ) (L : List ℕ)
    (hL : chainOkAux a0 L = true)
    (hlast : (a0 :: L).getLast (List.cons_ne_nil _ _) = 18869)
    (hpr : ∀ q ∈ a0 :: L, Nat.Prime q)
    (p : ℕ) (ha0 : a0 ≤ p) (hp : p < 18869) :
    ∃ a b : ℕ, Nat.Prime a ∧ Nat.Prime b ∧ a ≤ p ∧ p < b ∧
      (b ≤ a + 30 ∨ ∃ g ∈ bigGaps, g.1 = a ∧ g.2.1 = b) := by
  induction L generalizing a0 with
  | nil =>
    simp at hlast
    omega
  | cons b rest ih =>
    dsimp only [chainOkAux] at hL
    split_ifs at hL with hab
    rw [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at hab
    by_cases hpb : p < b
    · refine ⟨a0, b, hpr a0 (by simp), hpr b (by simp), ha0, hpb, ?_⟩
      rcases hab.2 with hsmall | ⟨g, hg, hga⟩
      · exact .inl hsmall
      · right
        rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at hga
        exact ⟨g, hg, hga.1, hga.2⟩
    · have ha_last : (b :: rest).getLast (List.cons_ne_nil _ _) = 18869 := by
        simpa [List.getLast_cons] using hlast
      exact ih b hL ha_last (fun q hq => hpr q (by simp [hq])) (by omega)

-- 3. Unconditional 2 ∈ s, Even d, Odd p, and elimination of 0 ≤ n ≤ 2

private lemma primorialFirst_pos (n : ℕ) : 0 < primorialFirst n := by
  unfold primorialFirst
  exact Finset.prod_pos (fun i _ => (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i).pos)

private lemma two_mem_and_odd_p {n p : ℕ} {s : Finset ℕ}
    (hs : s ∈ (Nat.primesBelow (2 * Nat.nth Nat.Prime n)).powersetCard (n + 1))
    (hlo : primorialFirst n * Nat.nth Nat.Prime (n + 1) ≤ ∏ r ∈ s, r)
    (hdvd : (∏ r ∈ s, r) ∣ p + 1) (hp : p.Prime) (hpd : (p + ∏ r ∈ s, r).Prime)
    (hno : ∀ r, p < r → r < p + ∏ r ∈ s, r → ¬ r.Prime) :
    2 ∈ s ∧ Even (∏ r ∈ s, r) ∧ Odd p := by
  set d := ∏ r ∈ s, r
  have hsub := (Finset.mem_powersetCard.mp hs).1
  have hprimes : ∀ r ∈ s, Nat.Prime r := fun r hr => Nat.prime_of_mem_primesBelow (hsub hr)
  have hnth1 : 3 ≤ Nat.nth Nat.Prime (n + 1) := by
    have h0 : Nat.nth Nat.Prime 0 = 2 := by simp
    have hlt : Nat.nth Nat.Prime 0 < Nat.nth Nat.Prime (n + 1) :=
      Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega : 0 < n + 1)
    omega
  have hd3 : 3 ≤ d := by
    have hp1 := primorialFirst_pos n
    have : 3 ≤ primorialFirst n * Nat.nth Nat.Prime (n + 1) := by nlinarith
    exact le_trans this hlo
  have htwo : 2 ∈ s := by
    by_contra hnot
    have hd_odd : d % 2 = 1 := by
      change (∏ r ∈ s, r) % 2 = 1
      clear hlo hdvd hp hpd hno hd3 hs hsub
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a t ha ih =>
        rw [Finset.prod_insert ha, Nat.mul_mod]
        have ha_mem : a ∈ insert a t := Finset.mem_insert_self a t
        have ha_prime : Nat.Prime a := hprimes a ha_mem
        have ha_ne2 : a ≠ 2 := fun h => hnot (h ▸ ha_mem)
        have ha_odd : a % 2 = 1 := by
          rcases ha_prime.eq_two_or_odd with h2 | hodd
          · exact absurd h2 ha_ne2
          · exact hodd
        have ht_odd : (∏ r ∈ t, r) % 2 = 1 :=
          ih (fun r hr => hprimes r (Finset.mem_insert_of_mem hr)) (fun h => hnot (Finset.mem_insert_of_mem h))
        rw [ha_odd, ht_odd]
    rcases hp.eq_two_or_odd with h2 | hp_odd
    · subst h2
      have hdeq : d = 3 := by
        have := Nat.le_of_dvd (by decide : 0 < 3) hdvd
        omega
      rw [hdeq] at hno
      exact hno 3 (by decide) (by decide) Nat.prime_three
    · have hpd_even : (p + d) % 2 = 0 := by omega
      rcases hpd.eq_two_or_odd with hpd2 | hpd_odd
      · omega
      · omega
  have h2dvd : 2 ∣ d := Finset.dvd_prod_of_mem _ htwo
  have heven_d : Even d := even_iff_two_dvd.mpr h2dvd
  have h2dvd_p1 : 2 ∣ p + 1 := dvd_trans h2dvd hdvd
  have hp_odd : Odd p := by
    rcases hp.eq_two_or_odd with h2 | hodd
    · subst h2
      omega
    · exact Nat.odd_iff.mpr hodd
  exact ⟨htwo, heven_d, hp_odd⟩

private lemma primorialFirst_1 : primorialFirst 1 = 2 := by
  simp [primorialFirst]

private lemma primorialFirst_2 : primorialFirst 2 = 6 := by
  simp [primorialFirst, Finset.prod_range_succ]

private lemma primorialFirst_3 : primorialFirst 3 = 30 := by
  simp [primorialFirst, Finset.prod_range_succ]

private lemma primorialFirst_4 : primorialFirst 4 = 210 := by
  have hc : Nat.count Nat.Prime 7 = 3 := by rw [Nat.count_eq_card_filter_range]; decide
  have h3 : Nat.nth Nat.Prime 3 = 7 := by rw [← hc]; exact Nat.nth_count (by decide : Nat.Prime 7)
  simp [primorialFirst, Finset.prod_range_succ, h3]

private lemma n1_unique_d :
    ∀ s ∈ (Nat.primesBelow 6).powersetCard 2, 10 ≤ (∏ r ∈ s, r) → (∏ r ∈ s, r) < 12 →
      ∏ r ∈ s, r = 10 := by
  decide

private lemma n2_unique_d :
    ∀ s ∈ (Nat.primesBelow 10).powersetCard 3, 42 ≤ (∏ r ∈ s, r) → (∏ r ∈ s, r) < 60 →
      ∏ r ∈ s, r = 42 := by
  decide

private lemma n3_unique_s :
    ∀ s ∈ (Nat.primesBelow 14).powersetCard 4, 330 ≤ (∏ r ∈ s, r) → (∏ r ∈ s, r) < 420 →
      s = {2, 3, 5, 11} ∨ s = {2, 3, 5, 13} := by
  decide

private lemma prod_330 : ∏ r ∈ ({2, 3, 5, 11} : Finset ℕ), r = 330 := by
  rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_singleton]
  rfl

private lemma prod_390 : ∏ r ∈ ({2, 3, 5, 13} : Finset ℕ), r = 390 := by
  rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_singleton]
  rfl

private lemma succ_eq_330 {p : ℕ} (h : p + 1 = 330) : p = 329 := by omega
private lemma succ_eq_390 {p : ℕ} (h : p + 1 = 390) : p = 389 := by omega

private lemma case_n0 (s : Finset ℕ)
    (hs : s ∈ (Nat.primesBelow (2 * Nat.nth Nat.Prime 0)).powersetCard 1)
    (hlo : primorialFirst 0 * Nat.nth Nat.Prime 1 ≤ ∏ r ∈ s, r)
    (htwo : 2 ∈ s) : False := by
  have hcard : s.card = 1 := (Finset.mem_powersetCard.mp hs).2
  obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hcard
  have ha : a = 2 := (Finset.mem_singleton.mp htwo).symm
  subst ha
  have h1 : primorialFirst 0 * Nat.nth Nat.Prime 1 = 3 := by simp [primorialFirst]
  rw [Finset.prod_singleton] at hlo
  omega

private lemma case_n1 (s : Finset ℕ)
    (hs : s ∈ (Nat.primesBelow (2 * Nat.nth Nat.Prime 1)).powersetCard 2)
    (hlo : primorialFirst 1 * Nat.nth Nat.Prime 2 ≤ ∏ r ∈ s, r)
    (hhi : ∏ r ∈ s, r < 2 * primorialFirst 2)
    (p : ℕ) (hdvd : (∏ r ∈ s, r) ∣ p + 1) (hp : p.Prime)
    (hno : ∀ r, p < r → r < p + ∏ r ∈ s, r → ¬ r.Prime) :
    ∃ u : ℕ, u < p ∧ primorialFirst 2 ∣ u + 1 ∧ u.Prime ∧ (u + primorialFirst 2).Prime ∧
      ∀ r, u < r → r < u + primorialFirst 2 → ¬ r.Prime := by
  have hs' : s ∈ (Nat.primesBelow 6).powersetCard 2 := by
    have h0 : Nat.nth Nat.Prime 1 = 3 := by simp
    simpa [h0] using hs
  have hlo' : 10 ≤ ∏ r ∈ s, r := by
    have h1 : primorialFirst 1 * Nat.nth Nat.Prime 2 = 10 := by simp [primorialFirst]
    omega
  have hhi' : ∏ r ∈ s, r < 12 := by rw [primorialFirst_2] at hhi; exact hhi
  have hd10 : ∏ r ∈ s, r = 10 := n1_unique_d s hs' hlo' hhi'
  rw [hd10] at hdvd hno
  by_cases h23 : 23 < p
  · obtain ⟨ha, hb, hc, hd⟩ := aligned_6_23
    rw [← primorialFirst_2] at ha hc hd
    exact ⟨23, h23, ha, hb, hc, hd⟩
  · rcases hdvd with ⟨k, hk⟩
    have hk_le : k ≤ 2 := by omega
    interval_cases k
    · exfalso; omega
    · have hp9 : p = 9 := by omega
      subst hp9
      exact absurd hp (by decide)
    · have hp19 : p = 19 := by omega
      subst hp19
      exact absurd (by decide : Nat.Prime 23) (hno 23 (by decide) (by decide))

private lemma case_n2 (s : Finset ℕ)
    (hs : s ∈ (Nat.primesBelow (2 * Nat.nth Nat.Prime 2)).powersetCard 3)
    (hlo : primorialFirst 2 * Nat.nth Nat.Prime 3 ≤ ∏ r ∈ s, r)
    (hhi : ∏ r ∈ s, r < 2 * primorialFirst 3)
    (p : ℕ) (hdvd : (∏ r ∈ s, r) ∣ p + 1) (hp : p.Prime) (hpd : (p + ∏ r ∈ s, r).Prime)
    (hno : ∀ r, p < r → r < p + ∏ r ∈ s, r → ¬ r.Prime) :
    ∃ u : ℕ, u < p ∧ primorialFirst 3 ∣ u + 1 ∧ u.Prime ∧ (u + primorialFirst 3).Prime ∧
      ∀ r, u < r → r < u + primorialFirst 3 → ¬ r.Prime := by
  have hs' : s ∈ (Nat.primesBelow 10).powersetCard 3 := by
    have h2 : Nat.nth Nat.Prime 2 = 5 := by simp
    simpa [h2] using hs
  have hlo' : 42 ≤ ∏ r ∈ s, r := by
    have hc : Nat.count Nat.Prime 7 = 3 := by rw [Nat.count_eq_card_filter_range]; decide
    have h3 : Nat.nth Nat.Prime 3 = 7 := by rw [← hc]; exact Nat.nth_count (by decide : Nat.Prime 7)
    rw [primorialFirst_2, h3] at hlo
    omega
  have hhi' : ∏ r ∈ s, r < 60 := by rw [primorialFirst_3] at hhi; exact hhi
  have hd42 : ∏ r ∈ s, r = 42 := n2_unique_d s hs' hlo' hhi'
  rw [hd42] at hdvd hpd hno
  by_cases h18869 : 18869 < p
  · obtain ⟨ha, hb, hc, hd⟩ := aligned_30_18869
    rw [← primorialFirst_3] at ha hc hd
    exact ⟨18869, h18869, ha, hb, hc, hd⟩
  · have hp_ne : p ≠ 18869 := by
      intro heq
      subst heq
      exact absurd hdvd (by decide)
    have hp_lt : p < 18869 := by omega
    obtain ⟨a, b, _, hb_prime, hap, hpb, hstep⟩ :=
      exists_step_of_chainOk 2 thinnedTail thinnedPrimes_chain thinnedPrimes_last thinnedPrimes_prime p
        hp.two_le hp_lt
    rcases hstep with hsmall | ⟨g, hg_mem, hga, hgb⟩
    · exfalso
      exact hno b hpb (by omega) hb_prime
    · exfalso
      obtain ⟨_, _, hgcd_lt, hcomp⟩ := bigGap_props hg_mem
      rw [hga, hgb] at hgcd_lt hcomp
      have hpa : p = a := by
        by_contra hne
        exact hcomp p (by omega) hpb hp
      have hq_eq : p + 42 = b := by
        by_contra hne
        rcases lt_trichotomy (p + 42) b with hlt | heq | hgt
        · exact hcomp (p + 42) (by omega) hlt hpd
        · exact hne heq
        · exact hno b (by omega) hgt hb_prime
      have hdvd_b : 42 ∣ b + 1 := by
        rw [← hq_eq, show p + 42 + 1 = (p + 1) + 42 by omega]
        exact dvd_add hdvd (dvd_refl 42)
      have hdvd_g : 42 ∣ Nat.gcd (p + 1) (b + 1) := Nat.dvd_gcd hdvd hdvd_b
      have hg_pos : 0 < Nat.gcd (p + 1) (b + 1) := Nat.gcd_pos_of_pos_left (b + 1) (by omega)
      have h42_le : 42 ≤ Nat.gcd (p + 1) (b + 1) := Nat.le_of_dvd hg_pos hdvd_g
      rw [← hpa] at hgcd_lt
      omega

-- 4. Strengthened open hypotheses for n = 3 and 4 ≤ n

def H1 : Prop :=
  ∀ s : Finset ℕ, s = {2, 3, 5, 11} ∨ s = {2, 3, 5, 13} →
  let d := ∏ r ∈ s, r
  ∀ p : ℕ, d ∣ p + 1 → 2 * d ≤ p + 1 → p.Prime → (p + d).Prime →
    (∀ r, p < r → r < p + d → ¬ r.Prime) →
    ∃ u : ℕ, u < p ∧ 210 ∣ u + 1 ∧ u.Prime ∧ (u + 210).Prime ∧
      ∀ r, u < r → r < u + 210 → ¬ r.Prime

def H2 : Prop :=
  ∀ (n : ℕ) (s : Finset ℕ), 4 ≤ n → Even n →
  s ∈ (Nat.primesBelow (2 * Nat.nth Nat.Prime n)).powersetCard (n + 1) →
  2 ∈ s →
  let d := ∏ r ∈ s, r
  let P := primorialFirst (n + 1)
  Even d →
  primorialFirst n * Nat.nth Nat.Prime (n + 1) ≤ d → d < 2 * P →
  ∀ p : ℕ, Odd p → d ∣ p + 1 → d ∣ p + d + 1 → p.Prime → (p + d).Prime →
    (∀ r, p < r → r < p + d → ¬ r.Prime) →
    ∃ u : ℕ, u < p ∧ P ∣ u + 1 ∧ u.Prime ∧ (u + P).Prime ∧
      ∀ r, u < r → r < u + P → ¬ r.Prime

def H3 : Prop :=
  ∀ (n : ℕ) (s : Finset ℕ), 5 ≤ n → Odd n →
  s ∈ (Nat.primesBelow (2 * Nat.nth Nat.Prime n)).powersetCard (n + 1) →
  2 ∈ s →
  let d := ∏ r ∈ s, r
  let P := primorialFirst (n + 1)
  Even d →
  primorialFirst n * Nat.nth Nat.Prime (n + 1) ≤ d → d < 2 * P →
  ∀ p : ℕ, Odd p → d ∣ p + 1 → d ∣ p + d + 1 → p.Prime → (p + d).Prime →
    (∀ r, p < r → r < p + d → ¬ r.Prime) →
    ∃ u : ℕ, u < p ∧ P ∣ u + 1 ∧ u.Prime ∧ (u + P).Prime ∧
      ∀ r, u < r → r < u + P → ¬ r.Prime

theorem main : H1 → H2 → H3 → OMA.R_oeis_a002110_R2.H2 := by
  intro h1 h2 h3 n s hs
  dsimp only
  intro hlo hhi p hdvd hp hpd hno
  obtain ⟨htwo, heven_d, hp_odd⟩ := two_mem_and_odd_p hs hlo hdvd hp hpd hno
  rcases eq_or_ne n 0 with rfl | hn0
  · exact (case_n0 s hs hlo htwo).elim
  rcases eq_or_ne n 1 with rfl | hn1
  · exact case_n1 s hs hlo hhi p hdvd hp hno
  rcases eq_or_ne n 2 with rfl | hn2
  · exact case_n2 s hs hlo hhi p hdvd hp hpd hno
  rcases eq_or_ne n 3 with rfl | hn3
  · have hs' : s ∈ (Nat.primesBelow 14).powersetCard 4 := by
      have hc : Nat.count Nat.Prime 7 = 3 := by rw [Nat.count_eq_card_filter_range]; decide
      have h3 : Nat.nth Nat.Prime 3 = 7 := by rw [← hc]; exact Nat.nth_count (by decide : Nat.Prime 7)
      simpa [h3] using hs
    have hlo' : 330 ≤ ∏ r ∈ s, r := by
      have hc : Nat.count Nat.Prime 11 = 4 := by rw [Nat.count_eq_card_filter_range]; decide
      have h4 : Nat.nth Nat.Prime 4 = 11 := by rw [← hc]; exact Nat.nth_count (by decide : Nat.Prime 11)
      rw [primorialFirst_3, h4] at hlo
      exact hlo
    have hhi' : ∏ r ∈ s, r < 420 := by rw [primorialFirst_4] at hhi; exact hhi
    have hs_eq := n3_unique_s s hs' hlo' hhi'
    have h2d : 2 * (∏ r ∈ s, r) ≤ p + 1 := by
      rcases hdvd with ⟨k, hk⟩
      have hk0 : k ≠ 0 := by intro hk0; subst hk0; simp at hk
      by_contra hlt2
      have hk1 : k = 1 := by
        have : k < 2 := by
          by_contra hk2
          have : 2 * (∏ r ∈ s, r) ≤ (∏ r ∈ s, r) * k := by
            rw [mul_comm]
            exact Nat.mul_le_mul_left (∏ r ∈ s, r) (by omega : 2 ≤ k)
          omega
        omega
      rw [hk1, mul_one] at hk
      rcases hs_eq with rfl | rfl
      · rw [prod_330] at hk
        have hp329 : p = 329 := succ_eq_330 hk
        subst hp329
        exact absurd hp (by decide +kernel)
      · rw [prod_390] at hk hpd
        have hp389 : p = 389 := succ_eq_390 hk
        rw [hp389] at hpd
        exact absurd hpd (by decide +kernel)
    simpa [primorialFirst_4] using h1 s hs_eq p hdvd h2d hp hpd hno
  have hn4 : 4 ≤ n := by omega
  have hdvd_next : (∏ r ∈ s, r) ∣ p + (∏ r ∈ s, r) + 1 := by
    rw [show p + (∏ r ∈ s, r) + 1 = (p + 1) + (∏ r ∈ s, r) by omega]
    exact dvd_add hdvd (dvd_refl _)
  rcases Nat.even_or_odd n with hev | hodd
  · exact h2 n s hn4 hev hs htwo heven_d hlo hhi p hp_odd hdvd hdvd_next hp hpd hno
  · have hn5 : 5 ≤ n := by
      by_contra hlt5
      have : n = 4 := by omega
      subst this
      exact absurd hodd (by decide)
    exact h3 n s hn5 hodd hs htwo heven_d hlo hhi p hp_odd hdvd hdvd_next hp hpd hno

end OMA.R_oeis_a002110_R2_H2_R1
