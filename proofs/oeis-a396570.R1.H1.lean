import OMAReductions.R_oeis_a396570_R1
import Mathlib.Tactic.IntervalCases

/-!
The rows list upper twin primes in intervals of length 100. Lean verifies each row
against trial division and decides the bounded sum problem using the verified rows.
The finite numerical classification is also recorded in OEIS A396570.
-/

namespace A396570Finite

open OMA.S_oeis_a396570


private def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71]

private theorem smallPrimes_eq :
    smallPrimes = (List.range 72).filter (fun p => decide p.Prime) := by
  decide +kernel

private def quickPrime (n : ℕ) : Bool :=
  decide (2 ≤ n) && smallPrimes.all fun q => decide (q = n ∨ n % q ≠ 0)

private theorem quickPrime_eq {n : ℕ} (hn : n < 5100) : quickPrime n = decide n.Prime := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  simp only [quickPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, smallPrimes_eq,
    List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨hn2, h⟩
    by_contra hnot
    have hm := Nat.minFac_sq_le_self (show 0 < n by omega) hnot
    have hbound : n.minFac < 72 := by
      by_contra hlarge
      have hsq := Nat.pow_le_pow_left (show 72 ≤ n.minFac by omega) 2
      omega
    have hprime := Nat.minFac_prime (show n ≠ 1 by omega)
    obtain hself | hrem := h n.minFac ⟨hbound, hprime⟩
    · exact hnot (hself ▸ hprime)
    · exact hrem (Nat.dvd_iff_mod_eq_zero.mp (Nat.minFac_dvd n))
  · intro hp
    refine ⟨hp.two_le, fun q ⟨_, hq⟩ => ?_⟩
    by_cases hmod : n % q = 0
    · exact Or.inl ((Nat.dvd_prime_two_le hp hq.two_le).mp (Nat.dvd_iff_mod_eq_zero.mpr hmod))
    · exact Or.inr hmod



private def twinTable : ℕ → List ℕ
  | 0 => [5, 7, 13, 19, 31, 43, 61, 73]
  | 1 => [103, 109, 139, 151, 181, 193, 199]
  | 2 => [229, 241, 271, 283]
  | 3 => [313, 349]
  | 4 => [421, 433, 463]
  | 5 => [523, 571]
  | 6 => [601, 619, 643, 661]
  | 7 => []
  | 8 => [811, 823, 829, 859, 883]
  | 9 => []
  | 10 => [1021, 1033, 1051, 1063, 1093]
  | 11 => [1153]
  | 12 => [1231, 1279, 1291]
  | 13 => [1303, 1321]
  | 14 => [1429, 1453, 1483, 1489]
  | 15 => []
  | 16 => [1609, 1621, 1669, 1699]
  | 17 => [1723, 1789]
  | 18 => [1873, 1879]
  | 19 => [1933, 1951, 1999]
  | 20 => [2029, 2083, 2089]
  | 21 => [2113, 2131, 2143]
  | 22 => [2239, 2269]
  | 23 => [2311, 2341, 2383]
  | 24 => []
  | 25 => [2551, 2593]
  | 26 => [2659, 2689]
  | 27 => [2713, 2731, 2791]
  | 28 => [2803]
  | 29 => [2971]
  | 30 => [3001]
  | 31 => [3121, 3169]
  | 32 => [3253, 3259]
  | 33 => [3301, 3331, 3361, 3373, 3391]
  | 34 => [3463, 3469]
  | 35 => [3529, 3541, 3559, 3583]
  | 36 => [3673]
  | 37 => [3769]
  | 38 => [3823, 3853]
  | 39 => [3919, 3931]
  | 40 => [4003, 4021, 4051, 4093]
  | 41 => [4129, 4159]
  | 42 => [4219, 4231, 4243, 4261, 4273]
  | 43 => [4339]
  | 44 => [4423, 4483]
  | 45 => [4519, 4549]
  | 46 => [4639, 4651]
  | 47 => [4723, 4789]
  | 48 => [4801]
  | 49 => [4933, 4969]
  | 50 => [5011, 5023]
  | _ => []

private def upperTwin (p : ℕ) : Bool := quickPrime p && quickPrime (p - 2)

private theorem upperTwin_iff {p : ℕ} (hp : p < 5100) :
    upperTwin p = true ↔ IsUpperTwinPrime p := by
  rw [upperTwin, quickPrime_eq hp, quickPrime_eq (show p - 2 < 5100 by omega)]
  simp [IsUpperTwinPrime]

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
private theorem twinTable_checked (b : ℕ) (hb : b < 51) :
    twinTable b = (List.range' (b * 100) 100).filter upperTwin := by
  interval_cases b
  all_goals decide +kernel

private def twin (p : ℕ) : Bool := (twinTable (p / 100)).contains p

private theorem twin_iff {p : ℕ} (hp : p < 5100) : twin p = true ↔ IsUpperTwinPrime p := by
  have hblock : p / 100 < 51 := by omega
  have hmem : p ∈ List.range' (p / 100 * 100) 100 := List.mem_range'_1.mpr ⟨by omega, by omega⟩
  rw [twin, List.contains_iff_mem, twinTable_checked _ hblock, List.mem_filter, and_iff_right hmem]
  exact upperTwin_iff hp

private def allTwins : List ℕ := (List.range 51).flatMap twinTable

private theorem mem_allTwins_iff {p : ℕ} :
    p ∈ allTwins ↔ p < 5100 ∧ IsUpperTwinPrime p := by
  constructor
  · intro hm
    obtain ⟨b, hb, hmem⟩ := List.mem_flatMap.mp hm
    have hb' := List.mem_range.mp hb
    rw [twinTable_checked _ hb', List.mem_filter, List.mem_range'_1] at hmem
    have hp : p < 5100 := by omega
    exact ⟨hp, (upperTwin_iff hp).mp hmem.2⟩
  · rintro ⟨hp, ht⟩
    apply List.mem_flatMap.mpr
    refine ⟨p / 100, List.mem_range.mpr (by omega), ?_⟩
    rw [twinTable_checked _ (by omega), List.mem_filter, List.mem_range'_1]
    exact ⟨⟨by omega, by omega⟩, (upperTwin_iff hp).mpr ht⟩

private def represented (n : ℕ) : Bool :=
  allTwins.any fun a => decide (a ≤ n ∧ a ≠ n - a) && twin (n - a)

private theorem represented_iff {n : ℕ} (hn : n < 5100) :
    represented n = true ↔
      ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ n = a + b := by
  constructor
  · intro h
    obtain ⟨a, ha, h⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have hb : n - a < 5100 := (Nat.sub_le _ _).trans_lt hn
    exact ⟨a, n - a, (mem_allTwins_iff.mp ha).2, (twin_iff hb).mp h.2, h.1.2, by omega⟩
  · rintro ⟨a, b, ha, hb, hne, hsum⟩
    have ha' : a < 5100 := by omega
    have hb' : b < 5100 := by omega
    apply List.any_eq_true.mpr
    refine ⟨a, mem_allTwins_iff.mpr ⟨ha', ha⟩, ?_⟩
    rw [show n - a = b by omega]
    simp [(twin_iff hb').mpr hb, hne, show a ≤ n by omega]

private def listed (n : ℕ) : Bool :=
  ([2, 8, 14, 98, 398, 404, 518, 698, 788, 908, 1118, 1148, 1268, 1358, 3248, 4208] : List ℕ).contains n

private def coverage (i : ℕ) : Bool :=
  if i < 834 then represented (6 * i + 2) == !listed (6 * i + 2) else true

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
private theorem coverage_checked (b : ℕ) (hb : b < 28) :
    ((List.range' (b * 30) 30).all coverage) = true := by
  interval_cases b
  all_goals decide +kernel

theorem checked_classification : OMA.R_oeis_a396570_R1.H1 := by
  intro n hn hmod
  let i := n / 6
  have hi : i < 834 := by dsimp [i]; omega
  have hindex : 6 * i + 2 = n := by dsimp [i]; omega
  have hmem : i ∈ List.range' (i / 30 * 30) 30 := List.mem_range'_1.mpr ⟨by omega, by omega⟩
  have hc := List.all_eq_true.mp (coverage_checked (i / 30) (by omega)) i hmem
  have hc' : represented n = !listed n := by
    apply beq_iff_eq.mp
    simpa only [coverage, if_pos hi, hindex] using hc
  have hl : listed n = true ↔
      n ∈ ({2, 8, 14, 98, 398, 404, 518, 698, 788, 908, 1118, 1148, 1268, 1358, 3248, 4208} : Set ℕ) := by
    simp [listed]
  rw [← represented_iff (by omega), ← hl, hc']
  cases listed n <;> decide

end A396570Finite

theorem OMA.solution : OMA.R_oeis_a396570_R1.H1 := by
  exact A396570Finite.checked_classification
