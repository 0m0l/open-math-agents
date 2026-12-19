import OMAReductions.R_OeisA38107_conjecture_R1_H1_R1
import Mathlib.NumberTheory.Chebyshev

/-! The tail estimate in reduction #178701 of Zhi-Wei Sun's A038107 conjecture.
Count primes in successive square intervals through index 255. From 256 onward,
Chebyshev's elementary bound is enough: the differences of
`2 (log n + 1) / ((n - 1) log 2)` dominate the individual reciprocals.
-/

namespace PrimeSquareTail
open OeisA38107 Finset Real

private def counts (i : ℕ) : ℕ :=
  (#[0, 0, 2, 4, 6, 9, 11, 15, 18, 22, 25, 30, 34, 39, 44, 48,
    54, 61, 66, 72, 78, 85, 92, 99, 105, 114, 122, 129, 137, 146, 154, 162,
    172, 181, 191, 200, 210, 219, 228, 240, 251, 263, 274, 283, 295, 306, 319, 329,
    342, 357, 367, 378, 393, 409, 421, 434, 445, 457, 474, 487, 503, 519, 532, 549,
    564, 578, 594, 609, 624, 641, 654, 675, 690, 705, 722, 739, 757, 779, 793, 811,
    834, 847, 867, 886, 906, 923, 939, 960, 982, 1000, 1018, 1038, 1058, 1077, 1100, 1121,
    1142, 1163, 1185, 1208, 1229, 1252, 1274, 1294, 1315, 1336, 1357, 1381, 1400, 1423, 1447, 1471,
    1498, 1523, 1547, 1572, 1594, 1617, 1646, 1667, 1686, 1715, 1743, 1766, 1796, 1821, 1848, 1877,
    1900, 1924, 1948, 1976, 2004, 2032, 2057, 2088, 2118, 2141, 2163, 2190, 2223, 2248, 2281, 2310,
    2334, 2366, 2392, 2426, 2456, 2489, 2515, 2547, 2580, 2607, 2637, 2672, 2702, 2729, 2757, 2788,
    2818, 2851, 2883, 2915, 2951, 2980, 3010, 3043, 3076, 3107, 3145, 3178, 3211, 3241, 3274, 3302,
    3338, 3377, 3407, 3436, 3476, 3512, 3551, 3585, 3625, 3656, 3695, 3731, 3765, 3795, 3834, 3868,
    3908, 3945, 3986, 4018, 4052, 4089, 4127, 4164, 4203, 4236, 4271, 4313, 4352, 4396, 4436, 4480,
    4515, 4551, 4589, 4627, 4669, 4707, 4743, 4781, 4821, 4857, 4899, 4942, 4978, 5022, 5065, 5106,
    5152, 5191, 5229, 5274, 5318, 5356, 5397, 5442, 5483, 5522, 5570, 5611, 5652, 5698, 5743, 5792,
    5835, 5882, 5926, 5968, 6018, 6059, 6101, 6147, 6186, 6232, 6275, 6320, 6365, 6414, 6454, 6495] : Array ℕ).getD i 0

private def divisorProduct : ℕ :=
  3350850684932979117652665123754814942022584063591740702576779884286208799035732771005626138126763314259280802118502282445926550135522251856727692533193070412811083330325659322041700029792166250734253390513754466045711240338462701034020262992581378423147276636643647155396305352541105541439434840109915068285430675068591638581980604162940383356586739198268782104924614076605793562865241982176207428620969776803149467431386807972438247689158656000000000000000000000000000000000000000000000000000000000000000

private def sieve (k : ℕ) : Bool :=
  if k ≤ 255 then decide k.Prime else k.gcd divisorProduct == 1

private theorem sieve_spec {k : ℕ} (hk : k < 256^2) : sieve k = true ↔ k.Prime := by
  unfold sieve
  split_ifs with h
  · simp
  · rw [beq_iff_eq, ← Nat.coprime_iff_gcd_eq_one,
        show divisorProduct = Nat.factorial 255 by decide +kernel]
    refine ⟨fun hc => ?_, fun hp => hp.coprime_factorial_of_lt (by omega)⟩
    have hf := (Nat.coprime_factorial_iff (by omega : k ≠ 1)).mp hc
    by_contra hnp
    have hm := Nat.minFac_sq_le_self (by omega : 0 < k) hnp
    have := Nat.pow_le_pow_left (by omega : 256 ≤ k.minFac) 2
    omega

private def increment (i : ℕ) : ℕ := Nat.count (fun j => sieve (i^2+j) = true) (2*i+1)

private theorem inc_ok (i : ℕ) (hi : i < 255) :
    increment i = Nat.count (fun j => Nat.Prime (i^2+j)) (2*i+1) := by
  unfold increment
  simp only [Nat.count_eq_card_filter_range]
  congr 1
  apply Finset.filter_congr
  intro j hj
  have hj' := Finset.mem_range.mp hj
  apply sieve_spec
  have := Nat.pow_le_pow_left (by omega : i+1 ≤ 255) 2
  nlinarith

-- Check each block separately so that the kernel can discard its intermediate calculations.
private def block (b : ℕ) := (List.range 16).all fun j =>
  let i := 16*b+j
  decide (255 ≤ i) || decide (counts (i+1) = counts i + increment i)

set_option maxRecDepth 8192 in
private theorem b0 : block 0 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem b1 : block 1 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem b2 : block 2 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem b3 : block 3 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem b4 : block 4 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem b5 : block 5 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem b6 : block 6 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem b7 : block 7 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem b8 : block 8 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem b9 : block 9 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem b10 : block 10 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem b11 : block 11 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem b12 : block 12 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem b13 : block 13 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem b14 : block 14 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem b15 : block 15 = true := by decide +kernel

set_option maxRecDepth 8192 in
private theorem increments (i : Fin 255) :
    counts (i.val+1) = counts i.val + increment i.val := by
  have blocks (b : Fin 16) : block b = true := by
    fin_cases b
    · exact b0
    · exact b1
    · exact b2
    · exact b3
    · exact b4
    · exact b5
    · exact b6
    · exact b7
    · exact b8
    · exact b9
    · exact b10
    · exact b11
    · exact b12
    · exact b13
    · exact b14
    · exact b15
  have h := blocks ⟨i.val/16, by omega⟩
  unfold block at h
  have e := List.all_eq_true.mp h (i.val % 16) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  change (decide (255 ≤ 16*(i.val/16)+i.val%16) || _) = true at e
  simpa [Nat.div_add_mod, Nat.not_le.mpr i.isLt] using e

set_option maxRecDepth 8192 in
private theorem counts_ok (i : ℕ) (hi : i < 256) : a i = counts i := by
  induction i with
  | zero => exact a_0
  | succ i ih =>
    have step := increments ⟨i, by omega⟩
    change counts (i+1) = counts i + increment i at step
    rw [← ih (by omega), inc_ok i (by omega)] at step
    simpa only [a, Nat.primesBelow_card_eq_primeCounting', Nat.primeCounting',
      show (i+1)^2 = i^2+(2*i+1) by ring, Nat.count_add] using step.symm

private def charge (i : ℕ) := (100000 + counts i - 1) / counts i

set_option maxRecDepth 8192 in
private theorem finite_bound :
    (∑ i ∈ Ico 5 256, 1 / (a i : ℝ)) ≤ 92/100 := by
  have cert : ∀ j : Fin 251, 100000 ≤ counts (5+j.val) * charge (5+j.val) := by decide +kernel
  have total : (∑ i ∈ Ico 5 256, charge i) ≤ 92000 := by decide +kernel
  have h := sum_le_sum (s := Ico 5 256) (g := fun i => (charge i : ℝ)) (f := fun i => 100000 / (a i : ℝ)) (by
    intro i hi
    obtain ⟨lo, hi⟩ := mem_Ico.mp hi
    have eq : 5 + (i-5) = i := by omega
    have h := cert ⟨i-5, by omega⟩
    change 100000 ≤ counts (5+(i-5)) * charge (5+(i-5)) at h
    rw [eq, ← counts_ok i hi] at h
    have ha : 0 < a i := Nat.pos_of_ne_zero (by intro e; simp [e] at h)
    exact (div_le_iff₀ (by exact_mod_cast ha)).2 (by rw [mul_comm]; exact_mod_cast h))
  simp_rw [show ∀ i, (100000 : ℝ) / (a i : ℝ) = 100000 * (1 / (a i : ℝ)) by intro i; ring] at h
  rw [← mul_sum, ← Nat.cast_sum] at h
  have ht : (↑(∑ i ∈ Ico 5 256, charge i) : ℝ) ≤ 92000 := by exact_mod_cast total
  linarith

private theorem sq_le_exp (k : ℕ) : (k+8)^2 ≤ 2^(k+7) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show k+1+7 = k+7+1 by omega, pow_succ 2 (k+7)]
    calc
      _ ≤ (k+8)^2 * 2 := by ring_nf; omega
      _ ≤ _ := Nat.mul_le_mul_right 2 ih

private theorem large_count (n : ℕ) (hn : 256 ≤ n) :
    (n : ℝ)*((n : ℝ)-1)*log 2 ≤ (a n : ℝ)*(2*log (n : ℝ)) := by
  let m := n^2-1
  have hn2 : 2 < n^2 := by nlinarith
  have hm : m+1 = n^2 := by dsimp [m]; omega
  have hmpos : 1 < m := by dsimp [m]; omega
  have hmR : (m:ℝ)+1 = (n:ℝ)^2 := by exact_mod_cast hm
  have hlog : log ((m:ℝ)+1) = 2*log (n:ℝ) := by rw [hmR, Real.log_pow]; norm_num
  have hlogm : log (m:ℝ) ≤ 2*log (n:ℝ) := hlog ▸ Real.log_le_log (by exact_mod_cast (show 0 < m by omega)) (by linarith)
  have hc : m.primeCounting = a n := by rw [a, Nat.primesBelow_card_eq_primeCounting', Nat.primeCounting_eq_primeCounting'_succ, hm]
  have lower := Chebyshev.psi_ge m
  have upper := Chebyshev.psi_le_primeCounting_mul_log m
  rw [hc] at upper
  have hpow := sq_le_exp (n-8)
  rw [show n-8+8 = n by omega, show n-8+7 = n-1 by omega] at hpow
  have hh : log ((n:ℝ)^2) ≤ log ((2:ℝ)^(n-1)) := Real.log_le_log (by positivity) (by exact_mod_cast hpow)
  rw [Real.log_pow, Real.log_pow, Nat.cast_sub (by omega : 1 ≤ n)] at hh
  norm_num only [Nat.cast_ofNat, Nat.cast_one] at hh
  rw [hlog] at lower
  nlinarith [mul_le_mul_of_nonneg_left hlogm (Nat.cast_nonneg (a n)),
    congrArg (fun x : ℝ => x * log 2) hmR]

private noncomputable def remainder (x : ℝ) := (2/log 2)*((log x+1)/(x-1))

private theorem majorant (n : ℕ) (hn : 256 ≤ n) :
    1/(a n : ℝ) ≤ remainder n - remainder (n+1) := by
  let x : ℝ := n
  have hx : 1 < x := by dsimp [x]; exact_mod_cast (show 1 < n by omega)
  have hl : 0 < log 2 := Real.log_pos (by norm_num)
  have hc := large_count n hn
  change x*(x-1)*log 2 ≤ (a n : ℝ)*(2*log x) at hc
  have ha : (0:ℝ) < a n := by
    by_contra! h
    have hz : (a n : ℝ) = 0 := le_antisymm h (Nat.cast_nonneg _)
    rw [hz, zero_mul] at hc
    have : 0 < x*(x-1)*log 2 := by positivity
    linarith
  have hm : (x-1)*(log (x+1)-log x) ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < (x+1)/x by positivity)
    rw [Real.log_div (by positivity) (by positivity)] at h
    have diff := Real.log_le_log (by positivity : 0 < x) (show x ≤ x+1 by linarith)
    have hh := (le_div_iff₀ (by positivity : 0 < x)).1 (show log (x+1)-log x+1 ≤ (x+1)/x by linarith)
    nlinarith
  calc
    1/(a n : ℝ) ≤ (2*log x)/(x*(x-1)*log 2) := (div_le_div_iff₀ ha (by positivity)).2 (by linarith)
    _ = (2/log 2)*(log x/(x*(x-1))) := by simp only [div_eq_mul_inv, mul_inv_rev]; ring
    _ ≤ (2/log 2)*((log x+1)/(x-1) - (log (x+1)+1)/x) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [div_sub_div _ _ (by linarith : x-1 ≠ 0) (by linarith : x ≠ 0), mul_comm (x-1) x]
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith only [hm]
    _ = remainder n - remainder (n+1) := by simp [remainder, x, mul_sub]

private noncomputable def pref (r : ℕ) := ∑ i ∈ range r, 1/(a i : ℝ)

private theorem rem_small : remainder 256 ≤ 20/255 := by
  have hl := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
  have hp := Real.log_pos (by norm_num : (1:ℝ)<2)
  unfold remainder
  rw [show (256:ℝ) = 2^8 by norm_num, Real.log_pow]
  norm_num at hl ⊢
  field_simp
  linarith

end PrimeSquareTail

open PrimeSquareTail in
theorem OMA.solution : OMA.R_OeisA38107_conjecture_R1_H1_R1.H1 := by
  change ∀ r, pref r - pref 5 < 1
  intro r
  have base : pref 256 - pref 5 ≤ 92/100 := by
    simpa only [pref, ← Finset.sum_Ico_eq_sub _ (by decide : 5 ≤ 256)] using finite_bound
  by_cases hr : r ≤ 256
  · have mono : pref r ≤ pref 256 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hr)
      intros; positivity
    linarith
  have bound (k : ℕ) : pref (256+k) + remainder (256+k) ≤ pref 256 + remainder 256 := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h := majorant (256+k) (by omega)
      change pref (256+k+1) + remainder (256+(k+1:ℕ)) ≤ _
      rw [show pref (256+k+1) = pref (256+k) + 1/(OeisA38107.a (256+k) : ℝ) by apply Finset.sum_range_succ]
      push_cast at h ⊢
      rw [← add_assoc (256 : ℝ)]
      linarith
  have b := bound (r-256)
  have eq : 256 + (r-256) = r := by omega
  have eqR : (256:ℝ) + ((r-256:ℕ):ℝ) = (r:ℝ) := by exact_mod_cast eq
  rw [eq,eqR] at b
  have hr' : (1:ℝ) < r := by exact_mod_cast (show 1 < r by omega)
  have pos : 0 ≤ remainder r := by unfold remainder; positivity [Real.log_nonneg (le_of_lt hr')]
  linarith [rem_small]
