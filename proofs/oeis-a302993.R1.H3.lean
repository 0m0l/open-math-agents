import OMAReductions.R_oeis_a302993_R1

/-
Count a periodic set of residues using capped prime valuations. The three smallest
primes contribute exact factors. For each remaining prime up to 400 a finite
table bounds its contribution below by a power of 4097/4096. Packed integer
arithmetic counts the successful residue classes. The strict margin above 7/100
absorbs an incomplete period and the integers with no prime factor above 400.
-/

namespace A302993Numeric

/- Each tail prime and the lower log-scores of its capped valuations. -/
set_option maxRecDepth 100000 in
def tailSpecs : List (Nat × List Nat) := [
  (7, [0, 547, 82, 11, 1, 0]),
  (11, [0, 356, 33, 3, 0]),
  (13, [0, 303, 24, 1, 0]),
  (17, [0, 234, 14, 0]),
  (19, [0, 210, 11, 0]),
  (23, [0, 174, 7, 0]),
  (29, [0, 138, 4, 0]),
  (31, [0, 130, 4, 0]),
  (37, [0, 109, 2, 0]),
  (41, [0, 98, 2, 0]),
  (43, [0, 94, 2, 0]),
  (47, [0, 86, 1, 0]),
  (53, [0, 76, 1, 0]),
  (59, [0, 68, 1, 0]),
  (61, [0, 66, 1, 0]),
  (67, [0, 60, 0]),
  (71, [0, 57, 0]),
  (73, [0, 55, 0]),
  (79, [0, 51, 0]),
  (83, [0, 49, 0]),
  (89, [0, 45, 0]),
  (97, [0, 42, 0]),
  (101, [0, 40, 0]),
  (103, [0, 39, 0]),
  (107, [0, 38, 0]),
  (109, [0, 37, 0]),
  (113, [0, 36, 0]),
  (127, [0, 32, 0]),
  (131, [0, 31, 0]),
  (137, [0, 29, 0]),
  (139, [0, 29, 0]),
  (149, [0, 27, 0]),
  (151, [0, 27, 0]),
  (157, [0, 26, 0]),
  (163, [0, 25, 0]),
  (167, [0, 24, 0]),
  (173, [0, 23, 0]),
  (179, [0, 22, 0]),
  (181, [0, 22, 0]),
  (191, [0, 21, 0]),
  (193, [0, 21, 0]),
  (197, [0, 20, 0]),
  (199, [0, 20, 0]),
  (211, [0, 19, 0]),
  (223, [0, 18, 0]),
  (227, [0, 18, 0]),
  (229, [0, 17, 0]),
  (233, [0, 17, 0]),
  (239, [0, 17, 0]),
  (241, [0, 16, 0]),
  (251, [0, 16, 0]),
  (257, [0, 15, 0]),
  (263, [0, 15, 0]),
  (269, [0, 15, 0]),
  (271, [0, 15, 0]),
  (277, [0, 14, 0]),
  (281, [0, 14, 0]),
  (283, [0, 14, 0]),
  (293, [0, 13, 0]),
  (307, [0, 13, 0]),
  (311, [0, 13, 0]),
  (313, [0, 13, 0]),
  (317, [0, 12, 0]),
  (331, [0, 12, 0]),
  (337, [0, 12, 0]),
  (347, [0, 11, 0]),
  (349, [0, 11, 0]),
  (353, [0, 11, 0]),
  (359, [0, 11, 0]),
  (367, [0, 11, 0]),
  (373, [0, 10, 0]),
  (379, [0, 10, 0]),
  (383, [0, 10, 0]),
  (389, [0, 10, 0]),
  (397, [0, 10, 0])]

/- Thresholds in lexicographic order for the capped valuations of 2, 3, and 5. -/
set_option maxRecDepth 100000 in
def thresholds : List Nat := [
  2840, 2093, 2679, 2807, 2833, 2840, 1661, 915, 1501, 1629, 1655, 1661,
  2408, 1661, 2248, 2376, 2402, 2408, 2691, 1944, 2530, 2658, 2684, 2691,
  2790, 2043, 2629, 2757, 2783, 2790, 2823, 2076, 2662, 2791, 2817, 2823,
  2834, 2087, 2674, 2802, 2828, 2834, 2840, 2093, 2679, 2807, 2833, 2840,
  1179, 432, 1018, 1146, 1172, 1179, 0, 0, 0, 0, 0, 0,
  747, 0, 587, 715, 741, 747, 1030, 283, 869, 997, 1023, 1030,
  1129, 382, 968, 1096, 1122, 1129, 1162, 415, 1001, 1130, 1156, 1162,
  1173, 426, 1013, 1141, 1167, 1173, 1179, 432, 1018, 1146, 1172, 1179,
  1926, 1179, 1765, 1893, 1919, 1926, 747, 0, 587, 715, 741, 747,
  1494, 747, 1334, 1462, 1488, 1494, 1777, 1030, 1616, 1744, 1770, 1777,
  1876, 1129, 1715, 1843, 1869, 1876, 1909, 1162, 1748, 1876, 1902, 1909,
  1920, 1173, 1760, 1888, 1914, 1920, 1926, 1179, 1765, 1893, 1919, 1926,
  2357, 1611, 2197, 2325, 2351, 2357, 1179, 432, 1018, 1146, 1172, 1179,
  1926, 1179, 1765, 1893, 1919, 1926, 2208, 1462, 2048, 2176, 2202, 2208,
  2307, 1560, 2147, 2275, 2301, 2307, 2341, 1594, 2180, 2308, 2334, 2341,
  2352, 1605, 2191, 2319, 2345, 2352, 2357, 1611, 2197, 2325, 2351, 2357,
  2592, 1845, 2431, 2559, 2585, 2592, 1413, 666, 1252, 1380, 1407, 1413,
  2160, 1413, 1999, 2127, 2153, 2160, 2443, 1696, 2282, 2410, 2436, 2443,
  2541, 1794, 2381, 2509, 2535, 2541, 2575, 1828, 2414, 2542, 2568, 2575,
  2586, 1839, 2425, 2553, 2579, 2586, 2592, 1845, 2431, 2559, 2585, 2592,
  2714, 1967, 2553, 2681, 2707, 2714, 1535, 789, 1375, 1503, 1529, 1535,
  2282, 1535, 2122, 2250, 2276, 2282, 2565, 1818, 2404, 2532, 2558, 2565,
  2664, 1917, 2503, 2631, 2657, 2664, 2697, 1950, 2536, 2664, 2691, 2697,
  2708, 1961, 2548, 2676, 2702, 2708, 2714, 1967, 2553, 2681, 2707, 2714,
  2776, 2030, 2616, 2744, 2770, 2776, 1598, 851, 1437, 1565, 1591, 1598,
  2345, 1598, 2184, 2312, 2338, 2345, 2627, 1881, 2467, 2595, 2621, 2627,
  2726, 1979, 2566, 2694, 2720, 2726, 2760, 2013, 2599, 2727, 2753, 2760,
  2771, 2024, 2610, 2738, 2764, 2771, 2776, 2030, 2616, 2744, 2770, 2776,
  2808, 2061, 2647, 2775, 2802, 2808, 1630, 883, 1469, 1597, 1623, 1630,
  2376, 1630, 2216, 2344, 2370, 2376, 2659, 1912, 2498, 2626, 2653, 2659,
  2758, 2011, 2597, 2725, 2751, 2758, 2791, 2044, 2631, 2759, 2785, 2791,
  2802, 2056, 2642, 2770, 2796, 2802, 2808, 2061, 2647, 2775, 2802, 2808,
  2824, 2077, 2663, 2791, 2817, 2824, 1646, 899, 1485, 1613, 1639, 1646,
  2392, 1646, 2232, 2360, 2386, 2392, 2675, 1928, 2514, 2642, 2668, 2675,
  2774, 2027, 2613, 2741, 2767, 2774, 2807, 2060, 2647, 2775, 2801, 2807,
  2818, 2072, 2658, 2786, 2812, 2818, 2824, 2077, 2663, 2791, 2817, 2824,
  2840, 2093, 2679, 2807, 2833, 2840, 1661, 915, 1501, 1629, 1655, 1661,
  2408, 1661, 2248, 2376, 2402, 2408, 2691, 1944, 2530, 2658, 2684, 2691,
  2790, 2043, 2629, 2757, 2783, 2790, 2823, 2076, 2662, 2791, 2817, 2823,
  2834, 2087, 2674, 2802, 2828, 2834, 2840, 2093, 2679, 2807, 2833, 2840]

def weight (p cap e : Nat) : Nat :=
  if e < cap then (p-1) * p^(cap-e-1) else 1

def denom (p cap e : Nat) : Nat := if 0 < e && e < cap then p^e else 1
def numer (p cap e : Nat) : Nat := if 0 < e && e < cap then p^e+1 else 1

def threshold (e₂ e₃ e₅ : Nat) : Nat := thresholds[(e₂*8+e₃)*6+e₅]?.getD 2841

def headStates : List (Nat × Nat × Nat) :=
  (List.range 10).flatMap fun e₂ =>
    (List.range 8).flatMap fun e₃ =>
      (List.range 6).map fun e₅ => (e₂,e₃,e₅)

def headRow : List (Nat × Nat) :=
  headStates.map fun (e₂,e₃,e₅) =>
    (2840 - threshold e₂ e₃ e₅, weight 2 9 e₂ * weight 3 7 e₃ * weight 5 5 e₅)

def tailRow (desc : Nat × List Nat) : List (Nat × Nat) :=
  let (p,ss) := desc
  (List.range ss.length).map fun e =>
    (ss[e]?.getD 0, weight p (ss.length-1) e)

/-- If an encoded digit contributes, the corresponding true tail factor is at least B^score. -/
def tailTest (desc : Nat × List Nat) : Bool :=
  let (p,ss) := desc
  (List.range ss.length).all fun e =>
    let k := ss[e]?.getD 0
    4097^k * denom p (ss.length-1) e ≤ 4096^k * numer p (ss.length-1) e

def headTest (es : Nat × Nat × Nat) : Bool :=
  let (e₂,e₃,e₅) := es
  let k := threshold e₂ e₃ e₅
  k ≤ 2840 &&
    2 * (denom 2 9 e₂ * denom 3 7 e₃ * denom 5 5 e₅) * 4096^k ≤
    (numer 2 9 e₂ * numer 3 7 e₃ * numer 5 5 e₅) * 4097^k

def digitBase : Nat := 2^1200
def cutoff : Nat := 2840

def encode (row : List (Nat × Nat)) : Nat :=
  (row.map fun entry => entry.2 * digitBase^entry.1).sum

def sumWeight (row : List (Nat × Nat)) : Nat := (row.map Prod.snd).sum

def packed : Nat := encode headRow * (tailSpecs.map (fun row => encode (tailRow row))).prod

def period : Nat := sumWeight headRow * (tailSpecs.map (fun row => sumWeight (tailRow row))).prod

def good : Nat := period - ((packed % digitBase^cutoff) % (digitBase-1))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem tail_scores_valid : tailSpecs.all tailTest = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem head_scores_valid : headStates.all headTest = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem period_small : period < digitBase - 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem density_bound : 7 * period < 100 * good := by decide +kernel

end A302993Numeric

open Finset
namespace A302993Pack

/-- Recover the total weight with score below a cutoff from the packed count. -/
theorem decode_bad {ι : Type*} (u : Finset ι) (score w : ι → ℕ)
    {B K : ℕ} (hB : 1 < B) (hK : 0 < K) (hM : ∑ i ∈ u, w i < B - 1) :
    ((∑ i ∈ u, w i * B ^ score i) % B ^ K) % (B - 1) =
      ∑ i ∈ u with score i < K, w i := by
  classical
  let L := u.filter (fun i => score i < K)
  let H := u.filter (fun i => ¬score i < K)
  have hsum : (∑ i ∈ L, w i * B ^ score i) + (∑ i ∈ H, w i * B ^ score i) =
      ∑ i ∈ u, w i * B ^ score i :=
    sum_filter_add_sum_filter_not u (fun i => score i < K) _
  have hW : ∑ i ∈ L, w i ≤ ∑ i ∈ u, w i :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by simp)
  have hlt : (∑ i ∈ L, w i * B ^ score i) < B ^ K := by
    calc
      (∑ i ∈ L, w i * B ^ score i) ≤ ∑ i ∈ L, w i * B ^ (K - 1) := by
        apply sum_le_sum
        intro i hi
        have h := (mem_filter.mp hi).2
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
      _ = (∑ i ∈ L, w i) * B ^ (K - 1) := (sum_mul ..).symm
      _ < B * B ^ (K - 1) := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
      _ = B ^ K := by rw [← pow_succ']; congr 1; omega
  have hdvd : B ^ K ∣ ∑ i ∈ H, w i * B ^ score i := by
    apply dvd_sum
    intro i hi
    exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow B (by simpa using (mem_filter.mp hi).2)) _
  have lowmod : (∑ i ∈ u, w i * B ^ score i) % B ^ K =
      (∑ i ∈ L, w i * B ^ score i) := by
    rw [← hsum, Nat.add_mod, Nat.mod_eq_zero_of_dvd hdvd, add_zero,
      Nat.mod_mod, Nat.mod_eq_of_lt hlt]
  have hBmod : B ≡ 1 [MOD B-1] := Nat.modEq_sub (by omega)
  have hrem : (∑ i ∈ L, w i * B ^ score i) ≡ (∑ i ∈ L, w i) [MOD B-1] := by
    apply Nat.ModEq.sum
    intro i _
    simpa using (hBmod.pow (score i)).mul_left (w i)
  rw [lowmod, hrem, Nat.mod_eq_of_lt (lt_of_le_of_lt hW hM)]

/-- The complementary weight extracted by the concrete certificate. -/
theorem decode_good {ι : Type*} (u : Finset ι) (score w : ι → ℕ)
    {B K : ℕ} (hB : 1 < B) (hK : 0 < K) (hM : ∑ i ∈ u, w i < B - 1) :
    (∑ i ∈ u, w i) - ((∑ i ∈ u, w i * B ^ score i) % B ^ K) % (B-1) =
      ∑ i ∈ u with K ≤ score i, w i := by
  rw [decode_bad u score w hB hK hM]
  have h := sum_filter_add_sum_filter_not u (fun i => score i < K) w
  simp only [not_lt] at h
  omega

end A302993Pack

open Finset

namespace A302993CRT

/-- A truncated valuation, with zero in the last divisibility class. -/
def cappedVal (p cap n : ℕ) : Fin (cap + 1) :=
  ⟨if n = 0 then cap else min cap (n.factorization p), by split <;> omega⟩

/-- The number of representatives of one capped valuation in a prime-power period. -/
def stateCount (p cap e : ℕ) : ℕ :=
  if e < cap then (p - 1) * p ^ (cap - e - 1) else 1

theorem cappedVal_dvd_iff {p cap k : ℕ} (hp : p.Prime) (hk : k ≤ cap) (n : ℕ) :
    k ≤ (cappedVal p cap n).val ↔ p ^ k ∣ n := by
  by_cases hn : n = 0
  · simp [hn, cappedVal, hk]
  · simp [cappedVal, hn, hk, hp.pow_dvd_iff_le_factorization hn]

theorem cappedVal_mod {p cap M : ℕ} (hp : p.Prime) (hM : p ^ cap ∣ M) (n : ℕ) :
    cappedVal p cap (n % M) = cappedVal p cap n := by
  apply Fin.ext
  have h (k : ℕ) (hk : k ≤ cap) :
      p ^ k ∣ n % M ↔ p ^ k ∣ n := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero,
      Nat.mod_mod_of_dvd n ((Nat.pow_dvd_pow p hk).trans hM)]
  apply Nat.le_antisymm
  · rw [cappedVal_dvd_iff hp (Nat.le_of_lt_succ (cappedVal p cap (n % M)).isLt),
      ← h _ (Nat.le_of_lt_succ (cappedVal p cap (n % M)).isLt),
      ← cappedVal_dvd_iff hp (Nat.le_of_lt_succ (cappedVal p cap (n % M)).isLt)]
  · rw [cappedVal_dvd_iff hp (Nat.le_of_lt_succ (cappedVal p cap n).isLt),
      h _ (Nat.le_of_lt_succ (cappedVal p cap n).isLt),
      ← cappedVal_dvd_iff hp (Nat.le_of_lt_succ (cappedVal p cap n).isLt)]

theorem factorization_eq_of_cappedVal_lt {p cap n : ℕ}
    (hn : n ≠ 0) (h : (cappedVal p cap n).val < cap) :
    n.factorization p = (cappedVal p cap n).val := by
  simp only [cappedVal, if_neg hn] at h ⊢
  omega

private theorem count_multiples {a : ℕ} (ha : 0 < a) (b : ℕ) :
    ((range (a * b)).filter (fun x => a ∣ x)).card = b := by
  have hinj : Function.Injective (fun x : ℕ => a * x) :=
    fun _ _ h => Nat.eq_of_mul_eq_mul_left ha h
  have hset : (range (a * b)).filter (fun x => a ∣ x) = (range b).image (fun x => a * x) := by
    ext x
    simp only [mem_filter, mem_range, mem_image]
    constructor
    · rintro ⟨hlt, y, rfl⟩
      exact ⟨y, Nat.lt_of_mul_lt_mul_left hlt, rfl⟩
    · rintro ⟨y, hlt, rfl⟩
      exact ⟨Nat.mul_lt_mul_of_pos_left hlt ha, dvd_mul_right a y⟩
  rw [hset, card_image_of_injective _ hinj, card_range]

private theorem count_pow_multiples {p cap k : ℕ} (hp : p.Prime) (hk : k ≤ cap) :
    ((range (p ^ cap)).filter (fun x => p ^ k ∣ x)).card = p ^ (cap - k) := by
  rw [← Nat.sub_add_cancel hk, pow_add, mul_comm]
  simpa only [Nat.add_sub_cancel] using count_multiples (pow_pos hp.pos k) (p ^ (cap - k))

/-- Switch between a finite residue type and the equivalent range of naturals. -/
theorem card_fin_filter (n : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    Fintype.card {x : Fin n // P x.val} = ((range n).filter P).card := by
  let e : {x : Fin n // P x.val} ≃ ↥((range n).filter P) :=
    { toFun := fun x => ⟨x.val.val, mem_filter.mpr ⟨mem_range.mpr x.val.isLt, x.property⟩⟩
      invFun := fun x =>
        ⟨⟨x.val, mem_range.mp (mem_filter.mp x.property).1⟩, (mem_filter.mp x.property).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simpa only [Fintype.card_coe] using Fintype.card_congr e

theorem card_cappedVal {p cap : ℕ} (hp : p.Prime) (e : Fin (cap + 1)) :
    Fintype.card {x : Fin (p ^ cap) // cappedVal p cap x.val = e} = stateCount p cap e.val := by
  rw [card_fin_filter (p ^ cap) (fun x => cappedVal p cap x = e)]
  by_cases he : e.val < cap
  · have he' : e.val ≤ cap := Nat.le_of_lt he
    have he'' : e.val + 1 ≤ cap := he
    let big := (range (p ^ cap)).filter (fun x => p ^ e.val ∣ x)
    let small := (range (p ^ cap)).filter (fun x => p ^ (e.val + 1) ∣ x)
    have hs : small ⊆ big := by
      intro x hx
      obtain ⟨hx₁, hx₂⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hx₁, (Nat.pow_dvd_pow p (Nat.le_succ e.val)).trans hx₂⟩
    have hset : (range (p ^ cap)).filter (fun x => cappedVal p cap x = e) = big \ small := by
      ext x
      simp only [big, small, mem_filter, mem_sdiff, ← cappedVal_dvd_iff hp he',
        ← cappedVal_dvd_iff hp he'']
      constructor
      · rintro ⟨hx, h⟩
        simp [hx, h]
      · rintro ⟨⟨hx, hl⟩, hu⟩
        refine ⟨hx, Fin.ext ?_⟩
        have hnot : ¬ e.val + 1 ≤ (cappedVal p cap x).val := fun h => hu ⟨hx, h⟩
        omega
    rw [hset, card_sdiff_of_subset hs, count_pow_multiples hp he', count_pow_multiples hp he'',
      stateCount, if_pos he]
    rw [show cap - e.val = (cap - (e.val + 1)) + 1 by omega, pow_succ', Nat.sub_mul, Nat.add_sub_cancel, one_mul]
  · have heq : e.val = cap := by have := e.isLt; omega
    have hset : (range (p ^ cap)).filter (fun x => cappedVal p cap x = e) =
        (range (p ^ cap)).filter (fun x => p ^ cap ∣ x) := by
      ext x
      simp only [mem_filter, ← cappedVal_dvd_iff hp le_rfl]
      constructor
      · rintro ⟨hx, h⟩
        exact ⟨hx, h.symm ▸ heq.ge⟩
      · rintro ⟨hx, h⟩
        refine ⟨hx, Fin.ext ?_⟩
        have := (cappedVal p cap x).isLt
        omega
    rw [hset, count_pow_multiples hp le_rfl, Nat.sub_self, pow_zero, stateCount, if_neg he]

section CRT

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Chinese remainder equivalence with coordinates equal to ordinary remainders. -/
noncomputable def crt (q : ι → ℕ) (hq : ∀ i, 0 < q i)
    (hcop : Pairwise (fun i j => (q i).Coprime (q j))) :
    Fin (∏ i, q i) ≃ (∀ i, Fin (q i)) := by
  classical
  let f (x : Fin (∏ i, q i)) (i : ι) : Fin (q i) := ⟨x.val % q i, Nat.mod_lt _ (hq i)⟩
  refine Equiv.ofBijective f ((Fintype.bijective_iff_surjective_and_card f).2 ⟨?_, by simp⟩)
  intro a
  let z := Nat.chineseRemainderOfFinset (fun i => (a i).val) q univ
    (fun i _ => (hq i).ne') (fun _ _ _ _ h => hcop h)
  have hz : z.val < ∏ i, q i := Nat.chineseRemainderOfFinset_lt_prod ..
  refine ⟨⟨z.val, hz⟩, funext fun i => Fin.ext ?_⟩
  change z.val % q i = (a i).val
  have hzmod : z.val % q i = (a i).val % q i := z.property i (mem_univ i)
  exact hzmod.trans (Nat.mod_eq_of_lt (a i).isLt)

theorem crt_apply_val (q : ι → ℕ) (hq : ∀ i, 0 < q i)
    (hcop : Pairwise (fun i j => (q i).Coprime (q j))) (x : Fin (∏ i, q i)) (i : ι) :
    (crt q hq hcop x i).val = x.val % q i := rfl

theorem card_good (p cap : ι → ℕ) (hp : ∀ i, (p i).Prime) (hd : Function.Injective p)
    (Good : (∀ i, Fin (cap i + 1)) → Prop) [DecidablePred Good] :
    Fintype.card {x : Fin (∏ i, p i ^ cap i) // Good (fun i => cappedVal (p i) (cap i) x.val)} =
      ∑ v ∈ univ.filter Good, ∏ i, stateCount (p i) (cap i) (v i).val := by
  classical
  let q : ι → ℕ := fun i => p i ^ cap i
  let qpos (i : ι) : 0 < q i := pow_pos (hp i).pos _
  let qcop : Pairwise (fun i j => (q i).Coprime (q j)) := fun {i j} hij =>
    Nat.coprime_pow_primes (cap i) (cap j) (hp i) (hp j) (hd.ne hij)
  let val (a : ∀ i, Fin (q i)) (i : ι) : Fin (cap i + 1) := cappedVal (p i) (cap i) (a i).val
  have hval (x : Fin (∏ i, q i)) :
      (fun i => cappedVal (p i) (cap i) x.val) = val (crt q qpos qcop x) := by
    funext i
    simp only [val, crt_apply_val]
    exact (cappedVal_mod (hp i) (dvd_refl (q i)) x.val).symm
  let e : {x : Fin (∏ i, q i) // Good (fun i => cappedVal (p i) (cap i) x.val)} ≃
      {a : (∀ i, Fin (q i)) // Good (val a)} :=
    (crt q qpos qcop).subtypeEquiv fun x => by rw [hval]
  rw [Fintype.card_congr e, Fintype.card_subtype]
  let s := univ.filter (fun a => Good (val a))
  have hmaps : (s : Set (∀ i, Fin (q i))).MapsTo val (univ.filter Good) := by
    intro a ha
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  apply Finset.sum_congr rfl
  intro v hv
  have hgood : Good v := (mem_filter.mp hv).2
  have hfiber : s.filter (fun a => val a = v) = univ.filter (fun a => val a = v) := by
    ext a
    simp only [s, mem_filter, mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ hgood, h⟩⟩
  rw [hfiber, ← Fintype.card_subtype]
  let e' : {a : (∀ i, Fin (q i)) // val a = v} ≃
      {a : (∀ i, Fin (q i)) // ∀ i, cappedVal (p i) (cap i) (a i).val = v i} :=
    Equiv.subtypeEquivRight fun _ => funext_iff
  let e'' := Equiv.subtypePiEquivPi
    (p := fun i (a : Fin (q i)) => cappedVal (p i) (cap i) a.val = v i)
  rw [Fintype.card_congr (e'.trans e''), Fintype.card_pi]
  exact Finset.prod_congr rfl fun i _ => card_cappedVal (hp i) (v i)

/-- Count good residue classes directly in one period of natural numbers. -/
theorem card_good_range (p cap : ι → ℕ) (hp : ∀ i, (p i).Prime) (hd : Function.Injective p)
    (Good : (∀ i, Fin (cap i + 1)) → Prop) [DecidablePred Good] :
    ((range (∏ i, p i ^ cap i)).filter (fun n => Good (fun i => cappedVal (p i) (cap i) n))).card =
      ∑ v ∈ univ.filter Good, ∏ i, stateCount (p i) (cap i) (v i).val :=
  (card_fin_filter _ _).symm.trans (card_good p cap hp hd Good)

omit [DecidableEq ι] in
/-- A condition on all capped valuations is periodic modulo the joint period. -/
theorem good_mod_iff (p cap : ι → ℕ) (hp : ∀ i, (p i).Prime)
    (Good : (∀ i, Fin (cap i + 1)) → Prop) (n : ℕ) :
    Good (fun i => cappedVal (p i) (cap i) (n % (∏ j, p j ^ cap j))) ↔
      Good (fun i => cappedVal (p i) (cap i) n) := by
  have h i : p i ^ cap i ∣ ∏ j, p j ^ cap j := Finset.dvd_prod_of_mem _ (mem_univ i)
  simp only [cappedVal_mod (hp _) (h _)]

end CRT

/-- The product valuation weights partition all residue classes in the period. -/
theorem total_weight {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p cap : ι → ℕ) (hp : ∀ i, (p i).Prime) (hd : Function.Injective p) :
    (∑ v : ∀ i, Fin (cap i + 1), ∏ i, stateCount (p i) (cap i) (v i).val) =
      ∏ i, p i ^ cap i := by
  simpa using (card_good_range p cap hp hd (fun _ => True)).symm

/-- Multiplying row polynomials packs the weighted tuple scores as digits. The offset may
depend on the complete head tuple, whereas each tail score depends on its own coordinate. -/
theorem packed_weight {H T : Type*} [Fintype H] [Fintype T] [DecidableEq H] [DecidableEq T]
    (α : H ⊕ T → Type*) [∀ i, Fintype (α i)] (w : ∀ i, α i → ℕ)
    (offset : (∀ i : H, α (.inl i)) → ℕ) (score : ∀ i : T, α (.inr i) → ℕ) (B : ℕ) :
    (∑ v : ∀ i, α i, (∏ i, w i (v i)) *
      B ^ (offset (fun i => v (.inl i)) + ∑ i, score i (v (.inr i)))) =
    (∑ head : ∀ i : H, α (.inl i), (∏ i, w (.inl i) (head i)) * B ^ offset head) *
      (∏ i : T, ∑ e : α (.inr i), w (.inr i) e * B ^ score i e) := by
  classical
  rw [← (Equiv.sumPiEquivProdPi α).symm.sum_comp, Fintype.sum_prod_type, Finset.sum_mul,
    Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  simp [Fintype.prod_sum_type, Equiv.sumPiEquivProdPi, pow_add, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, mul_assoc, mul_left_comm, mul_comm]


end A302993CRT

open Finset
namespace A302993Tables
open A302993Numeric

abbrev Head := Fin 3
abbrev Tail := Fin tailSpecs.length
abbrev Index := Head ⊕ Tail

def spec (j : Tail) : ℕ × List ℕ := tailSpecs[j]
def headPrime : Head → ℕ := ![2,3,5]
def headCap : Head → ℕ := ![9,7,5]
def prime : Index → ℕ := Sum.elim headPrime (fun j => (spec j).1)
def cap : Index → ℕ := Sum.elim headCap (fun j => (spec j).2.length - 1)

abbrev Exponents := (i : Index) → Fin (cap i + 1)
abbrev HeadExps := (i : Head) → Fin (cap (.inl i) + 1)
abbrev TailExps := (i : Tail) → Fin (cap (.inr i) + 1)

def headNeed (v : HeadExps) : ℕ := threshold (v 0).val (v 1).val (v 2).val
def headScore (v : HeadExps) : ℕ := cutoff - headNeed v
def tailScore (j : Tail) (v : Fin (cap (.inr j) + 1)) : ℕ := (spec j).2[v.val]?.getD 0
def w (i : Index) (v : Fin (cap i + 1)) : ℕ := weight (prime i) (cap i) v.val

def score (v : Exponents) : ℕ :=
  headScore (fun i => v (.inl i)) + ∑ j, tailScore j (v (.inr j))

def W (v : Exponents) : ℕ := ∏ i, w i (v i)

theorem all_primes : ∀ i, (prime i).Prime := by decide +kernel
theorem primes_injective : Function.Injective prime := by
  have h : ∀ i j : Index, prime i = prime j → i = j := by decide +kernel
  exact fun i j hij => h i j hij

theorem threshold_le (v : HeadExps) : headNeed v ≤ cutoff := by
  have h : ∀ a : Fin 10, ∀ b : Fin 8, ∀ c : Fin 6, threshold a b c ≤ cutoff := by
    decide +kernel
  exact h (v 0) (v 1) (v 2)

theorem modulus_eq : (∏ i, prime i ^ cap i) = period := by decide +kernel
theorem modulus_pos : 0 < ∏ i, prime i ^ cap i :=
  Finset.prod_pos (fun i _ => pow_pos (all_primes i).pos _)

end A302993Tables

open Finset
namespace A302993Tables
open A302993Numeric

set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem head_encode_eq :
    (∑ head : HeadExps, (∏ i, w (.inl i) (head i)) * digitBase ^ headScore head) =
    encode headRow := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem tail_encode_eq :
    (∏ j : Tail, ∑ e : Fin (cap (.inr j)+1), w (.inr j) e * digitBase ^ tailScore j e) =
    (tailSpecs.map (fun row => encode (tailRow row))).prod := by decide +kernel

end A302993Tables

open Finset

namespace A302993Product

/-- Only exact positive valuations below the cap contribute to a certified factor. -/
def numerator (p c e : ℕ) : ℕ := if 0 < e ∧ e < c then p ^ e + 1 else 1

def denominator (p c e : ℕ) : ℕ := if 0 < e ∧ e < c then p ^ e else 1

theorem denominator_pos {p : ℕ} (hp : 0 < p) (c e : ℕ) :
    0 < denominator p c e := by
  unfold denominator
  split
  · exact pow_pos hp _
  · decide

private theorem ratio_nonneg (p c e : ℕ) :
    0 ≤ (numerator p c e : ℝ) / denominator p c e := by positivity

/-- The table factor at an omitted prime is one, including when that prime does not divide m. -/
theorem product_lower (m : ℕ) (primes : Finset ℕ) (cap exp : ℕ → ℕ)
    (bound : ∀ p ∈ primes, p ≤ 400)
    (exactVal : ∀ p ∈ primes, 0 < exp p → exp p < cap p → m.factorization p = exp p) :
    (∏ p ∈ primes, (numerator p (cap p) (exp p) : ℝ) / denominator p (cap p) (exp p)) ≤
      ∏ p ∈ m.primeFactors.filter (fun p => p ≤ 400),
        (1 + 1 / (p : ℝ) ^ m.factorization p) := by
  classical
  let active := primes.filter (fun p => 0 < exp p ∧ exp p < cap p)
  have hsub : active ⊆ m.primeFactors.filter (fun p => p ≤ 400) := by
    intro p hp
    obtain ⟨hmem, hpos, hlt⟩ := mem_filter.mp hp
    refine mem_filter.mpr ⟨?_, bound p hmem⟩
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, exactVal p hmem hpos hlt]
    exact hpos.ne'
  have hprod :
      (∏ p ∈ primes, (numerator p (cap p) (exp p) : ℝ) / denominator p (cap p) (exp p)) =
        ∏ p ∈ active, (1 + 1 / (p : ℝ) ^ m.factorization p) := by
    rw [show active = primes.filter _ from rfl, prod_filter]
    apply prod_congr rfl
    intro p hp
    by_cases h : 0 < exp p ∧ exp p < cap p
    · have hpPos := Nat.pos_of_mem_primeFactors (mem_filter.mp (hsub (mem_filter.mpr ⟨hp,h⟩))).1
      have hpR : 0 < (p : ℝ) ^ exp p := pow_pos (by exact_mod_cast hpPos) _
      simp only [numerator, denominator, if_pos h, exactVal p hp h.1 h.2, Nat.cast_add,
        Nat.cast_one, Nat.cast_pow, add_div, div_self hpR.ne']
    · simp [numerator, denominator, h]
  rw [hprod]
  exact prod_le_prod_of_subset_of_one_le hsub (fun _ _ => by positivity)
    (fun _ _ _ => by exact le_add_of_nonneg_right (by positivity))

/-- A successful head threshold and sufficient tail score give the exact H3 product bound. -/
theorem reaches_two {m base threshold : ℕ} (hb : 0 < base) (head tail : Finset ℕ)
    (disjoint : Disjoint head tail) (cap exp score : ℕ → ℕ)
    (pos : ∀ p ∈ head ∪ tail, 0 < p)
    (bound : ∀ p ∈ head ∪ tail, p ≤ 400)
    (exactVal : ∀ p ∈ head ∪ tail, 0 < exp p → exp p < cap p → m.factorization p = exp p)
    (row : ∀ p ∈ tail, (base+1) ^ score p * denominator p (cap p) (exp p) ≤
                         base ^ score p * numerator p (cap p) (exp p))
    (threshold_ok : 2 * (∏ p ∈ head, denominator p (cap p) (exp p)) * base ^ threshold ≤
                       (∏ p ∈ head, numerator p (cap p) (exp p)) * (base+1) ^ threshold)
    (enough : threshold ≤ ∑ p ∈ tail, score p) :
    (2 : ℝ) ≤ ∏ p ∈ m.primeFactors.filter (fun p => p ≤ 400),
        (1 + 1 / (p : ℝ) ^ m.factorization p) := by
  classical
  let num := fun p => numerator p (cap p) (exp p)
  let den := fun p => denominator p (cap p) (exp p)
  let B : ℝ := ((base+1 : ℕ) : ℝ) / base
  have hbR : 0 < (base : ℝ) := by exact_mod_cast hb
  have hB : 1 ≤ B := by
    simp only [B, le_div_iff₀ hbR, one_mul, Nat.cast_add_one]
    linarith
  have hden (p : ℕ) (hp : p ∈ head ∪ tail) : (0 : ℝ) < den p := by
    exact_mod_cast denominator_pos (pos p hp) (cap p) (exp p)
  have hrow (p : ℕ) (hp : p ∈ tail) : B ^ score p ≤ (num p : ℝ) / den p := by
    rw [le_div_iff₀ (hden p (mem_union_right _ hp))]
    unfold B
    rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (pow_pos hbR _), mul_comm (num p : ℝ)]
    exact_mod_cast row p hp
  have hprod_den : (0 : ℝ) < ∏ p ∈ head, (den p : ℝ) :=
    prod_pos fun p hp => hden p (mem_union_left _ hp)
  have hhead :
      (2 : ℝ) ≤ (∏ p ∈ head, ((num p : ℝ) / den p)) * B ^ threshold := by
    rw [prod_div_distrib, show B = ((base+1 : ℕ) : ℝ) / base from rfl, div_pow, div_mul_div_comm,
      le_div_iff₀ (mul_pos hprod_den (pow_pos hbR _)), ← mul_assoc]
    exact_mod_cast threshold_ok
  have htail : B ^ threshold ≤ ∏ p ∈ tail, ((num p : ℝ) / den p) := calc
    B ^ threshold ≤ B ^ (∑ p ∈ tail, score p) := pow_le_pow_right₀ hB enough
    _ = ∏ p ∈ tail, B ^ score p := (prod_pow_eq_pow_sum ..).symm
    _ ≤ _ := prod_le_prod (fun _ _ => pow_nonneg (zero_le_one.trans hB) _) hrow
  have hhead_nonneg : (0 : ℝ) ≤ ∏ p ∈ head, ((num p : ℝ) / den p) :=
    prod_nonneg fun p _ => ratio_nonneg p _ _
  have hjoined := hhead.trans (mul_le_mul_of_nonneg_left htail hhead_nonneg)
  rw [← prod_union disjoint] at hjoined
  exact hjoined.trans (product_lower m (head ∪ tail) cap exp bound exactVal)

end A302993Product
namespace A302993Pointwise

open Finset A302993CRT A302993Numeric A302993Product

def headThreshold (m : ℕ) : ℕ :=
  threshold (cappedVal 2 9 m).val (cappedVal 3 7 m).val (cappedVal 5 5 m).val

def tailScore (m : ℕ) (spec : ℕ × List ℕ) : ℕ :=
  spec.2[(cappedVal spec.1 (spec.2.length-1) m).val]?.getD 0

def Good (m : ℕ) : Prop := headThreshold m ≤ (tailSpecs.map (tailScore m)).sum

instance instDecidableGood (m : ℕ) : Decidable (Good m) := inferInstanceAs (Decidable (_ ≤ _))

private theorem all_heads {e₂ e₃ e₅ : ℕ} (h₂ : e₂ < 10) (h₃ : e₃ < 8) (h₅ : e₅ < 6) :
    (e₂,e₃,e₅) ∈ headStates := by
  apply List.mem_flatMap.mpr
  refine ⟨e₂, List.mem_range.mpr h₂, List.mem_flatMap.mpr ?_⟩
  exact ⟨e₃, List.mem_range.mpr h₃, List.mem_map.mpr ⟨e₅, List.mem_range.mpr h₅, rfl⟩⟩

private theorem head_check (m : ℕ) :
    let a := (cappedVal 2 9 m).val
    let b := (cappedVal 3 7 m).val
    let c := (cappedVal 5 5 m).val
    headThreshold m ≤ 2840 ∧
      2 * (denom 2 9 a * denom 3 7 b * denom 5 5 c) * 4096 ^ headThreshold m ≤
        (numer 2 9 a * numer 3 7 b * numer 5 5 c) * 4097 ^ headThreshold m := by
  have hs := all_heads (cappedVal 2 9 m).isLt (cappedVal 3 7 m).isLt (cappedVal 5 5 m).isLt
  have hh := List.all_eq_true.mp head_scores_valid _ hs
  simpa only [headTest, Bool.and_eq_true, decide_eq_true_eq, headThreshold] using hh

theorem good_iff_offset (m : ℕ) : Good m ↔
    2840 ≤ (2840 - headThreshold m) + (tailSpecs.map (tailScore m)).sum := by
  have h := (head_check m).1
  unfold Good
  omega

private def tailKeys : List ℕ := tailSpecs.map Prod.fst
private def scoresAt (p : ℕ) : List ℕ := (tailSpecs.lookup p).getD []

private theorem table_nodup : tailKeys.Nodup := by decide +kernel

private theorem table_shape (s : ℕ × List ℕ) (hs : s ∈ tailSpecs) :
    7 ≤ s.1 ∧ s.1 ≤ 400 ∧ 0 < s.2.length ∧ scoresAt s.1 = s.2 := by
  have h : tailSpecs.all (fun r => decide (7 ≤ r.1 ∧ r.1 ≤ 400 ∧
      0 < r.2.length ∧ scoresAt r.1 = r.2)) = true := by decide +kernel
  simpa only [decide_eq_true_eq] using List.all_eq_true.mp h s hs

private def headSet : Finset ℕ := {2,3,5}
private def capAt (p : ℕ) :=
  if p = 2 then 9 else if p = 3 then 7 else if p = 5 then 5 else (scoresAt p).length - 1

private theorem cap_tail (s : ℕ × List ℕ) (hs : s ∈ tailSpecs) :
    capAt s.1 = s.2.length - 1 := by
  obtain ⟨h, _, _, he⟩ := table_shape s hs
  simp only [capAt, if_neg (show s.1 ≠ 2 by omega), if_neg (show s.1 ≠ 3 by omega),
    if_neg (show s.1 ≠ 5 by omega), he]

private theorem key_range {p : ℕ} (hp : p ∈ tailKeys.toFinset) : 7 ≤ p ∧ p ≤ 400 := by
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
  exact ⟨(table_shape _ hs).1, (table_shape _ hs).2.1⟩

private theorem key_disjoint : Disjoint headSet tailKeys.toFinset := by
  apply disjoint_left.mpr
  intro p hh ht
  have hl := (key_range ht).1
  simp [headSet] at hh
  omega

private theorem key_bounds (p : ℕ) (hp : p ∈ headSet ∪ tailKeys.toFinset) : 0 < p ∧ p ≤ 400 := by
  rcases mem_union.mp hp with h | h
  · simp [headSet] at h
    omega
  · have := key_range h
    omega

private theorem denom_eq (p c e : ℕ) : denominator p c e = denom p c e := by
  simp [denominator, denom]

private theorem numer_eq (p c e : ℕ) : numerator p c e = numer p c e := by
  simp [numerator, numer]

private def exponentAt (m p : ℕ) : ℕ := (cappedVal p (capAt p) m).val
private def scoreAt (m p : ℕ) : ℕ := (scoresAt p)[exponentAt m p]?.getD 0

private theorem scores_agree (m : ℕ) (s : ℕ × List ℕ) (hs : s ∈ tailSpecs) :
    scoreAt m s.1 = tailScore m s := by
  have hv : exponentAt m s.1 = (cappedVal s.1 (s.2.length-1) m).val :=
    congrArg (fun c => (cappedVal s.1 c m).val) (cap_tail s hs)
  simp only [scoreAt, hv, (table_shape s hs).2.2.2, tailScore]

private theorem scores_sum (m : ℕ) :
    ∑ p ∈ tailKeys.toFinset, scoreAt m p = (tailSpecs.map (tailScore m)).sum := by
  rw [List.sum_toFinset _ table_nodup]
  apply congrArg List.sum
  rw [tailKeys, List.map_map]
  exact List.map_congr_left fun s hs => scores_agree m s hs

private theorem row_check (m p : ℕ) (hp : p ∈ tailKeys.toFinset) :
    4097 ^ scoreAt m p * denominator p (capAt p) (exponentAt m p) ≤
      4096 ^ scoreAt m p * numerator p (capAt p) (exponentAt m p) := by
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
  rcases s with ⟨p,ss⟩
  have hshape := table_shape _ hs
  have hcap : capAt p = ss.length - 1 := cap_tail _ hs
  have hlen := hshape.2.2.1
  have he := (cappedVal p (capAt p) m).isLt
  have hemem : exponentAt m p ∈ List.range ss.length := by
    apply List.mem_range.mpr
    change (cappedVal p (capAt p) m).val < ss.length
    change 0 < ss.length at hlen
    omega
  have hr := List.all_eq_true.mp tail_scores_valid _ hs
  have hh := List.all_eq_true.mp hr _ hemem
  simpa only [denom_eq, numer_eq, scoreAt, hshape.2.2.2, hcap, decide_eq_true_eq] using hh

private theorem head_factor (f : ℕ → ℕ) :
    ∏ p ∈ headSet, f p = f 2 * f 3 * f 5 := by
  simp [headSet, mul_assoc]

theorem sound (m : ℕ) (hm : 0 < m) (good : Good m) :
    (2 : ℝ) ≤ ∏ p ∈ m.primeFactors.filter (fun p => p ≤ 400),
      (1 + 1 / (p : ℝ) ^ m.factorization p) := by
  apply reaches_two (m := m) (base := 4096) (threshold := headThreshold m) (by decide)
    headSet tailKeys.toFinset key_disjoint capAt (exponentAt m) (scoreAt m)
    (fun p hp => (key_bounds p hp).1) (fun p hp => (key_bounds p hp).2)
  · intro p _ _ hlt
    exact factorization_eq_of_cappedVal_lt hm.ne' hlt
  · exact row_check m
  · rw [head_factor, head_factor]
    have e2 : exponentAt m 2 = (cappedVal 2 9 m).val := rfl
    have e3 : exponentAt m 3 = (cappedVal 3 7 m).val := rfl
    have e5 : exponentAt m 5 = (cappedVal 5 5 m).val := rfl
    simpa only [e2, e3, e5, show capAt 2 = 9 from rfl, show capAt 3 = 7 from rfl, show capAt 5 = 5 from rfl,
      denom_eq, numer_eq, show 4096 + 1 = 4097 from rfl] using (head_check m).2
  · rw [scores_sum]
    exact good

end A302993Pointwise
namespace A302993Pointwise

/-- The indexed score used in the CRT count implies the local product inequality. -/
theorem indexed_sound (m : ℕ) (hm : 0 < m)
    (h : A302993Numeric.cutoff ≤ A302993Tables.score
        (fun i => A302993CRT.cappedVal (A302993Tables.prime i) (A302993Tables.cap i) m)) :
    (2 : ℝ) ≤ ∏ p ∈ m.primeFactors.filter (fun p => p ≤ 400),
      (1 + 1 / (p : ℝ) ^ m.factorization p) := by
  apply sound m hm
  rw [good_iff_offset]
  let xs := A302993Numeric.tailSpecs
  have ht : (xs.map (tailScore m)).sum = ∑ i : Fin xs.length, tailScore m xs[i.val] := by
    have hlist : (List.ofFn (fun i : Fin xs.length => xs[i.val])).map (tailScore m) =
        List.ofFn (fun i : Fin xs.length => tailScore m xs[i.val]) := List.map_ofFn
    rw [List.ofFn_getElem] at hlist
    rw [hlist, Fin.sum_ofFn]
  change 2840 ≤ (2840 - headThreshold m) + (xs.map (tailScore m)).sum
  rw [ht]
  exact h

end A302993Pointwise

open Filter Finset

private theorem periodic_count_lower (P : ℕ → Prop) [DecidablePred P] {M X : ℕ}
    (hM : 0 < M) (hP : ∀ a, P (a % M) → P a) :
    ((range M).filter P).card * (X / M) ≤
      ((range X).filter (fun a => 0 < a ∧ P a)).card + 1 := by
  let residue := (range M).filter P
  let all := (range X).filter P
  let f : ℕ × ℕ → ℕ := fun x => x.1 + M * x.2
  have hcard : (residue.product (range (X / M))).card ≤ all.card := by
    apply card_le_card_of_injOn f
    · intro x hx
      obtain ⟨hr, hj⟩ := mem_product.mp hx
      obtain ⟨hrange, hres⟩ := mem_filter.mp hr
      have hlt := mem_range.mp hrange
      have hk := mem_range.mp hj
      have hfull : M * (X / M) ≤ X := by
        have eq := Nat.mod_add_div X M
        omega
      have hf : f x < X := calc
        f x < M * (x.2 + 1) := by dsimp [f]; rw [Nat.mul_succ]; omega
        _ ≤ M * (X / M) := Nat.mul_le_mul_left M (by omega)
        _ ≤ X := hfull
      have hmod : f x % M = x.1 := by
        dsimp [f]
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
      exact mem_filter.mpr ⟨mem_range.mpr hf, hP _ (hmod ▸ hres)⟩
    · intro x hx y hy hxy
      have hxr : x.1 < M := mem_range.mp (mem_filter.mp (mem_product.mp hx).1).1
      have hyr : y.1 < M := mem_range.mp (mem_filter.mp (mem_product.mp hy).1).1
      have he : x.1 = y.1 := by
        simpa only [f, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hxr, Nat.mod_eq_of_lt hyr]
          using congrArg (fun a => a % M) hxy
      change x.1 + M * x.2 = y.1 + M * y.2 at hxy
      rw [he] at hxy
      exact Prod.ext he (Nat.eq_of_mul_eq_mul_left hM (Nat.add_left_cancel hxy))
  have hpositive : all.erase 0 = (range X).filter (fun a => 0 < a ∧ P a) := by
    ext a
    simp only [all, mem_erase, mem_filter, Nat.pos_iff_ne_zero]
    tauto
  change (residue ×ˢ range (X / M)).card ≤ all.card at hcard
  rw [card_product, card_range] at hcard
  have hzero : all.card ≤ (all.erase 0).card + 1 := by
    by_cases h : 0 ∈ all
    · exact (card_erase_add_one h).ge
    · rw [erase_eq_of_notMem h]
      omega
  exact hcard.trans (hpositive ▸ hzero)

private theorem periodic_count_linear (P : ℕ → Prop) [DecidablePred P] {M X : ℕ}
    (hM : 0 < M) (hP : ∀ a, P (a % M) → P a) :
    (((range M).filter P).card : ℝ) / (M : ℝ) * (X : ℝ) -
      ((((range M).filter P).card : ℝ) + 1) ≤
      (((range X).filter (fun a => 0 < a ∧ P a)).card : ℝ) := by
  let A := ((range M).filter P).card
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  have hQ : (X : ℝ) / (M : ℝ) ≤ ((X / M : ℕ) : ℝ) + 1 := by
    apply (div_le_iff₀ hMR).mpr
    have hcast : (X : ℝ) < (M : ℝ) * (((X / M : ℕ) : ℝ) + 1) := by
      exact_mod_cast (Nat.lt_mul_div_succ X hM)
    simpa only [mul_comm] using hcast.le
  have hcount : (A : ℝ) * ((X / M : ℕ) : ℝ) ≤
      (((range X).filter (fun a => 0 < a ∧ P a)).card : ℝ) + 1 := by
    exact_mod_cast (periodic_count_lower P (X := X) hM hP)
  have happrox : (A : ℝ) / (M : ℝ) * (X : ℝ) ≤
      (A : ℝ) * ((X / M : ℕ) : ℝ) + (A : ℝ) := calc
    _ = (A : ℝ) * ((X : ℝ) / (M : ℝ)) := by ring
    _ ≤ (A : ℝ) * (((X / M : ℕ) : ℝ) + 1) := mul_le_mul_of_nonneg_left hQ (by positivity)
    _ = _ := by ring
  change (A : ℝ) / (M : ℝ) * (X : ℝ) - ((A : ℝ) + 1) ≤ _
  linarith only [happrox, hcount]

private theorem periodic_count_eventually (P : ℕ → Prop) [DecidablePred P] {M : ℕ}
    (hM : 0 < M) (hP : ∀ a, P (a % M) → P a) {c : ℝ}
    (hc : c < (((range M).filter P).card : ℝ) / (M : ℝ)) :
    ∀ᶠ n : ℕ in atTop,
      c * (10 : ℝ) ^ n ≤ (((range (10 ^ n)).filter (fun a => 0 < a ∧ P a)).card : ℝ) := by
  let A := ((range M).filter P).card
  let δ := (A : ℝ) / (M : ℝ) - c
  have hδ : 0 < δ := sub_pos.mpr hc
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (((A : ℝ) + 1) / δ) (by norm_num : (1 : ℝ) < 10)
  refine eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
  have hpow : (10 : ℝ) ^ N ≤ (10 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn
  have hδn : (A : ℝ) + 1 ≤ (10 : ℝ) ^ n * δ := (div_le_iff₀ hδ).mp (hN.le.trans hpow)
  have hlower : (A : ℝ) / (M : ℝ) * (10 : ℝ) ^ n - ((A : ℝ) + 1) ≤
      (((range (10 ^ n)).filter (fun a => 0 < a ∧ P a)).card : ℝ) := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using periodic_count_linear P (X := 10 ^ n) hM hP
  apply le_trans _ hlower
  dsimp [δ] at hδn
  nlinarith only [hδn]

open Finset Filter Topology Asymptotics

namespace Smooth400

private theorem exponent_bound {n m p : ℕ} (hpos : 0 < m) (hcut : m < 10 ^ n) :
    m.factorization p ≤ 4 * n := by
  by_cases hp : p.Prime
  · apply (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp
    calc
      2 ^ m.factorization p ≤ p ^ m.factorization p := Nat.pow_le_pow_left hp.two_le _
      _ ≤ m := Nat.le_of_dvd hpos
        ((hp.pow_dvd_iff_le_factorization hpos.ne').mpr le_rfl)
      _ ≤ 10 ^ n := hcut.le
      _ ≤ 2 ^ (4 * n) := by
        rw [pow_mul]
        exact Nat.pow_le_pow_left (by decide : (10 : ℕ) ≤ 2 ^ 4) _
  · rw [Nat.factorization_eq_zero_of_not_prime m hp]
    exact Nat.zero_le _

private theorem card_bound (n : ℕ) :
    ((range (10 ^ n)).filter fun m => 0 < m ∧ ∀ p ∈ m.primeFactors, p ≤ 400).card ≤
      (4 * n + 1) ^ 401 := by
  classical
  let C := (range (10 ^ n)).filter fun m => 0 < m ∧ ∀ p ∈ m.primeFactors, p ≤ 400
  have hpos (m : C) : 0 < (m : ℕ) := (mem_filter.mp m.prop).2.1
  have hcut (m : C) : (m : ℕ) < 10 ^ n := mem_range.mp (mem_filter.mp m.prop).1
  have hsupport (m : C) {p : ℕ} (hp : ¬ p < 401) : (m : ℕ).factorization p = 0 := by
    by_contra h
    have hm : p ∈ (m : ℕ).primeFactors := by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff]
      exact h
    have hle := (mem_filter.mp m.prop).2.2 p hm
    omega
  let coords (m : C) (p : Fin 401) : Fin (4 * n + 1) :=
    ⟨(m : ℕ).factorization p, Nat.lt_succ_of_le (exponent_bound (hpos m) (hcut m))⟩
  have hinj : Function.Injective coords := by
    intro a b heq
    apply Subtype.ext
    apply Nat.eq_of_factorization_eq (hpos a).ne' (hpos b).ne'
    intro p
    by_cases hp : p < 401
    · exact congrArg (fun f : Fin 401 → Fin (4 * n + 1) => (f ⟨p, hp⟩).val) heq
    · rw [hsupport a hp, hsupport b hp]
  simpa [C, Fintype.card_fun] using Fintype.card_le_of_injective coords hinj

/-- Positive integers with no prime divisor greater than 400 have zero decimal-cutoff density. -/
theorem eventually_card_le {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop,
      (((range (10 ^ n)).filter fun m => 0 < m ∧ ∀ p ∈ m.primeFactors, p ≤ 400).card : ℝ) ≤
        δ * (10 : ℝ) ^ n := by
  classical
  have hlog : 0 < Real.log (10 : ℝ) := Real.log_pos (by norm_num)
  have hg := (isLittleO_pow_exp_pos_mul_atTop 401 hlog).comp_tendsto
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  have hc : 0 < δ / (5 : ℝ)^401 := by positivity
  filter_upwards [hg.bound hc, eventually_ge_atTop (1 : ℕ)] with n hn h1
  have hpow : (n : ℝ)^401 ≤ (δ / (5 : ℝ)^401) * (10 : ℝ)^n := by
    simpa only [Function.comp_apply, mul_comm (Real.log (10 : ℝ)) (n : ℝ),
      Real.exp_nat_mul, Real.exp_log (by norm_num : 0 < (10 : ℝ)), Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ (n : ℝ)^401),
      abs_of_nonneg (by positivity : 0 ≤ (10 : ℝ)^n)] using hn
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast h1
  calc
    _ ≤ (4 * (n : ℝ) + 1)^401 := by exact_mod_cast card_bound n
    _ ≤ (5 * (n : ℝ))^401 := by
      gcongr
      linarith
    _ = (5 : ℝ)^401 * (n : ℝ)^401 := mul_pow _ _ _
    _ ≤ (5 : ℝ)^401 * ((δ / (5 : ℝ)^401) * (10 : ℝ)^n) :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = δ * (10 : ℝ)^n := by
      rw [← mul_assoc, mul_comm ((5 : ℝ)^401), div_mul_cancel₀ δ (by positivity)]

end Smooth400

namespace A302993Transfer

open Filter Finset

/-- A periodic certificate above seven percent, with sound local prime factors,
implies the source reduction after removing the negligible smooth exception. -/
theorem of_periodic (P : ℕ → Prop) [DecidablePred P] {M : ℕ}
    (hM : 0 < M) (hperiod : ∀ a, P (a % M) → P a)
    (hmass : 7 * M < 100 * ((range M).filter P).card)
    (hsound : ∀ m, 0 < m → P m →
      (2 : ℝ) ≤ ∏ p ∈ m.primeFactors.filter (fun p => p ≤ 400),
        (1 + 1 / (p : ℝ) ^ m.factorization p)) : OMA.R_oeis_a302993_R1.H3 := by
  classical
  let d : ℝ := (((range M).filter P).card : ℝ) / (M : ℝ)
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hd : (0.07 : ℝ) < d := by
    apply (lt_div_iff₀ hMr).2
    have h : (7 : ℝ) * (M : ℝ) < 100 * (((range M).filter P).card : ℝ) := by
      exact_mod_cast hmass
    linarith
  let δ : ℝ := (d - 0.07) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hc : (0.07 : ℝ) + δ < d := by dsimp [δ]; linarith
  have hn := periodic_count_eventually P hM hperiod hc
  apply Filter.Eventually.mono (hn.and (Smooth400.eventually_card_le hδ))
  rintro n ⟨hn, hsmall⟩
  let candidates : Finset ℕ := (range (10^n : ℕ)).filter (fun (m : ℕ) => 0 < m ∧ P m)
  let tail : Finset ℕ := (range (10^n : ℕ)).filter (fun (m : ℕ) => 0 < m ∧
    (2 : ℝ) ≤ (∏ p ∈ m.primeFactors.filter (fun p => p ≤ 400),
      (1 + 1 / (p : ℝ) ^ m.factorization p)) ∧ ∃ p ∈ m.primeFactors, 400 < p)
  let smooth : Finset ℕ := (range (10^n : ℕ)).filter (fun (m : ℕ) => 0 < m ∧ ∀ p ∈ m.primeFactors, p ≤ 400)
  have hsub : candidates ⊆ tail ∪ smooth := by
    intro m hm
    obtain ⟨hr, hp, hP⟩ := mem_filter.mp hm
    by_cases ht : ∃ p ∈ m.primeFactors, 400 < p
    · exact mem_union_left _ (mem_filter.mpr ⟨hr, hp, hsound m hp hP, ht⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hr, hp, fun p hpm =>
        le_of_not_gt (fun hgt => ht ⟨p, hpm, hgt⟩)⟩)
  have hcount : (candidates.card : ℝ) ≤ (tail.card : ℝ) + (smooth.card : ℝ) := by
    exact_mod_cast (card_le_card hsub).trans (card_union_le tail smooth)
  change (0.07 + δ) * (10 : ℝ)^n ≤ (candidates.card : ℝ) at hn
  change (smooth.card : ℝ) ≤ δ * (10 : ℝ)^n at hsmall
  change (0.07 : ℝ) * (10 : ℝ)^n ≤ (tail.card : ℝ)
  linarith only [hcount, hn, hsmall]

end A302993Transfer

namespace A302993Assembly
open Finset A302993Tables A302993Numeric

def exps (m : ℕ) : Exponents := fun i => A302993CRT.cappedVal (prime i) (cap i) m
def accepted (m : ℕ) : Prop := cutoff ≤ score (exps m)
instance (m : ℕ) : Decidable (accepted m) := inferInstanceAs (Decidable (cutoff ≤ score (exps m)))

def factorsAt (b : ℕ) : ℕ :=
  (∑ v : HeadExps, (∏ i, w (.inl i) (v i)) * b ^ headScore v) *
    (∏ i : Tail, ∑ e : Fin (cap (.inr i) + 1), w (.inr i) e * b ^ tailScore i e)

abbrev packedFactors := factorsAt digitBase

set_option maxRecDepth 5000 in
theorem packed_sum (b : ℕ) : (∑ v : Exponents, W v * b ^ score v) = factorsAt b := by
  unfold factorsAt W score
  exact A302993CRT.packed_weight (fun i => Fin (cap i + 1)) w headScore tailScore b

set_option maxRecDepth 5000 in
theorem h3_of_factors (hf : packedFactors = packed)
    (hsound : ∀ m, 0 < m → accepted m →
      (2 : ℝ) ≤ ∏ p ∈ m.primeFactors.filter (fun p => p ≤ 400),
        (1 + 1 / (p : ℝ) ^ m.factorization p)) : OMA.R_oeis_a302993_R1.H3 := by
  have hW : ∑ v : Exponents, W v = period := by
    exact (A302993CRT.total_weight prime cap all_primes primes_injective).trans modulus_eq
  have hE : (∑ v : Exponents, W v * digitBase ^ (score v)) = packed :=
    (packed_sum digitBase).trans hf
  have hcount : ((range (∏ i, prime i ^ cap i)).filter accepted).card = good := by
    have hbase : 1 < digitBase := by decide +kernel
    have hsmall : ∑ v : Exponents, W v < digitBase - 1 := hW.trans_lt period_small
    have h := A302993Pack.decode_good (univ : Finset Exponents) score W
      hbase (by decide : 0 < cutoff) hsmall
    rw [hW,hE] at h
    exact (A302993CRT.card_good_range prime cap all_primes primes_injective
      (fun v => cutoff ≤ score v)).trans h.symm
  apply A302993Transfer.of_periodic accepted modulus_pos _ _ hsound
  · exact fun a => (A302993CRT.good_mod_iff prime cap all_primes
      (fun v => cutoff ≤ score v) a).mp
  · rw [hcount,modulus_eq]
    exact density_bound

end A302993Assembly

theorem OMA.solution : OMA.R_oeis_a302993_R1.H3 := by
  apply A302993Assembly.h3_of_factors
  · unfold A302993Assembly.packedFactors A302993Assembly.factorsAt A302993Numeric.packed
    rw [A302993Tables.head_encode_eq, A302993Tables.tail_encode_eq]
  · exact A302993Pointwise.indexed_sound
