import OMAReductions.R_oeis_a275235_R1
import Mathlib.Analysis.Complex.ExponentialBounds

-- Step oeis-a275235.R1.H1: the verified finite range 8 ≤ n ≤ 3000.
-- Certificate by @manolosake, using the interval-cover plan of @seanm27lol.

/-- An integer gap bound on each of the five ranges. -/
private def gapBound (n : ℕ) : ℕ :=
  if n < 16 then 4 else if n < 64 then 6 else if n < 256 then 14
  else if n < 1024 then 20 else 34

/-- A prime endpoint covers every integer between it and the preceding endpoint. -/
private def validChain (g stop start : ℕ) : List ℕ → Bool
  | [] => decide (stop ≤ start)
  | p :: ps => decide (p.Prime ∧ start < p ∧ p ≤ start + g) && validChain g stop p ps

private theorem prime_after {g stop start n : ℕ} (ps : List ℕ)
    (hv : validChain g stop start ps = true) (hs : start ≤ n) (hn : n < stop) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p ≤ n + g := by
  induction ps generalizing start with
  | nil =>
    have h : stop ≤ start := by simpa [validChain] using hv
    omega
  | cons p ps ih =>
    simp only [validChain, Bool.and_eq_true, decide_eq_true_eq] at hv
    obtain ⟨⟨hp, _, hgap⟩, hrest⟩ := hv
    by_cases hnp : n < p
    · exact ⟨p, hp, hnp, by omega⟩
    · exact ih hrest (by omega)

private theorem gap_witness {n : ℕ} (hmin : 7 < n) (hmax : n ≤ 3000) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p ≤ n + gapBound n := by
  unfold gapBound
  split_ifs with h16 h64 h256 h1024
  · exact prime_after (g := 4) (start := 8) (stop := 16)
      [11, 13, 17] (by
        simp only [validChain, Bool.and_eq_true, decide_eq_true_eq]
        norm_num) (by omega) (by omega)
  · exact prime_after (g := 6) (start := 16) (stop := 64)
      [19, 23, 29, 31, 37, 43, 47, 53, 59, 61, 67] (by
        simp only [validChain, Bool.and_eq_true, decide_eq_true_eq]
        norm_num) (by omega) (by omega)
  · exact prime_after (g := 14) (start := 64) (stop := 256)
      [73, 83, 97, 109, 113, 127, 139, 151, 163, 173, 181, 193,
        199, 211, 223, 233, 241, 251, 263] (by
        simp only [validChain, Bool.and_eq_true, decide_eq_true_eq]
        norm_num) (by omega) (by omega)
  · exact prime_after (g := 20) (start := 256) (stop := 1024)
      [271, 283, 293, 313, 331, 349, 367, 383, 401, 421, 439, 457,
        467, 487, 503, 523, 541, 557, 577, 593, 613, 631, 647, 661,
        677, 691, 709, 727, 743, 761, 773, 787, 797, 811, 829, 839,
        859, 877, 887, 907, 919, 937, 953, 971, 991, 1009, 1021, 1039] (by
        simp only [validChain, Bool.and_eq_true, decide_eq_true_eq]
        norm_num) (by omega) (by omega)
  · exact prime_after (g := 34) (start := 1024) (stop := 3001)
      [1051, 1069, 1103, 1129, 1163, 1193, 1223, 1249, 1283, 1307, 1327, 1361,
        1381, 1409, 1439, 1471, 1499, 1531, 1559, 1583, 1613, 1637, 1669, 1699,
        1733, 1759, 1789, 1823, 1847, 1879, 1913, 1933, 1951, 1979, 2011, 2039,
        2069, 2099, 2131, 2161, 2179, 2213, 2243, 2273, 2297, 2311, 2341, 2371,
        2399, 2423, 2447, 2477, 2503, 2531, 2557, 2591, 2621, 2647, 2677, 2711,
        2741, 2767, 2801, 2833, 2861, 2887, 2917, 2939, 2971, 3001] (by
        simp only [validChain, Bool.and_eq_true, decide_eq_true_eq]
        norm_num) (by omega) (by omega)

private theorem log_gap {n k g : ℕ} (hbase : 2 ^ k ≤ n) (hk : 0 < k)
    (hgap : (g : ℝ) ≤ ((k : ℝ) * 2 / 3) ^ 2) : (g : ℝ) < Real.log n ^ 2 := by
  have htwo : (2 / 3 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog : (k : ℝ) * Real.log 2 ≤ Real.log n := by
    rw [← Real.log_pow]
    apply Real.log_le_log (by positivity)
    exact_mod_cast hbase
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h : (k : ℝ) * 2 / 3 < Real.log n := by
    linarith [mul_lt_mul_of_pos_left htwo hk']
  have hpos : 0 ≤ (k : ℝ) * 2 / 3 := by positivity
  have hsum : 0 < Real.log n + (k : ℝ) * 2 / 3 := by linarith
  nlinarith [mul_pos (sub_pos.mpr h) hsum]

private theorem bound_lt_log_sq {n : ℕ} (hn : 7 < n) :
    (gapBound n : ℝ) < Real.log n ^ 2 := by
  unfold gapBound
  split_ifs with h16 h64 h256 h1024
  · exact log_gap (k := 3) (by omega) (by decide) (by norm_num)
  · exact log_gap (k := 4) (by omega) (by decide) (by norm_num)
  · exact log_gap (k := 6) (by omega) (by decide) (by norm_num)
  · exact log_gap (k := 8) (by omega) (by decide) (by norm_num)
  · exact log_gap (k := 10) (by omega) (by decide) (by norm_num)

theorem OMA.solution : OMA.R_oeis_a275235_R1.H1 := by
  intro n hn hmax
  obtain ⟨p, hp, hnp, hbound⟩ := gap_witness hn hmax
  refine ⟨p, hp, hnp, ?_⟩
  have hcast : (p : ℝ) ≤ n + (gapBound n : ℝ) := by exact_mod_cast hbound
  linarith [bound_lt_log_sq hn]
