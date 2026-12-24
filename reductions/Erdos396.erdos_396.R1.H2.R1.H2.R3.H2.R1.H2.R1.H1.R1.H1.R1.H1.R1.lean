import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R1_H1_R1_H1_R1

/-! The first moment of the prime faults in reduction #87292. Exact quotient block counts yield a digit-free prime sum with error supported on p² ≤ 2b. Mathlib's Chebyshev.eventually_primeCounting_le proves that the entire digit discrepancy vanishes after normalization. The two remaining estimates are the medium-prime and large-prime harmonic main terms. The parent credits @CodeWhale44. -/

namespace FaultBlocks396

/-- Number of residues below the lower-half cutoff in a prefix of length `t`. -/
private def blockCount (p h t : Nat) : Nat :=
  (t / p) * h + min (t % p) h

private theorem blockCount_succ (p h t : Nat) (hp : 0 < p) (hh : h ≤ p) :
    blockCount p h (t+1) = blockCount p h t + if t % p < h then 1 else 0 := by
  have hr := Nat.mod_lt t hp
  have hr' : (t+1) % p = (t%p+1) % p := by
    exact (Nat.mod_add_mod t p 1).symm
  unfold blockCount
  by_cases wrap : t%p+1 = p
  · rw [wrap, Nat.mod_self] at hr'
    rw [Nat.succ_div_of_mod_eq_zero hr', hr', Nat.add_mul]
    simp only [Nat.one_mul, Nat.zero_min]
    split <;> omega
  · have bound : t%p+1 < p := by omega
    rw [Nat.mod_eq_of_lt bound] at hr'
    rw [Nat.succ_div_of_mod_ne_zero (by omega), hr']
    split <;> omega

/-- Exact count of the good cofactor digits in an arbitrary translated interval. -/
theorem count_interval (p h a len : Nat) (hp : 0 < p) (hh : h ≤ p) :
    ((List.range' a len).filter (fun q => decide (q%p < h))).length +
        blockCount p h a = blockCount p h (a+len) := by
  induction len with
  | zero => simp
  | succ n ih =>
    rw [List.range'_concat, List.filter_append, List.length_append]
    rw [show a+(n+1)=a+n+1 by omega, blockCount_succ p h (a+n) hp hh]
    simp only [Nat.one_mul]
    by_cases good : (a+n)%p<h
    · simp [good, List.filter]
      omega
    · simp [good, List.filter, ih]

/-- The upper-cube screen for a multiple is a single cutoff on its cofactor. -/
theorem cofactor_test (p q : Nat) (hp : 0 < p) :
    (2*(p*q)<p^3 ∧ 2*(((p*q)/p)%p)<p) ↔
      q < (p^2+1)/2 ∧ q%p < (p+1)/2 := by
  have cube : p^3 = p*(p^2) := by rw [Nat.pow_succ, Nat.mul_comm]
  have twice : 2*(p*q) = p*(2*q) := by
    rw [← Nat.mul_assoc, Nat.mul_comm 2 p, Nat.mul_assoc]
  rw [cube, twice, Nat.mul_lt_mul_left hp, Nat.mul_div_cancel_left _ hp]
  omega

/-- Number of multiples of `p`, including zero, strictly below the endpoint. -/
private def quotientEnd (p : Nat) : Nat → Nat
  | 0 => 0
  | m+1 => m/p+1

private theorem quotientEnd_step (p m : Nat) :
    quotientEnd p (m+1) = quotientEnd p m + if p ∣ m then 1 else 0 := by
  cases m with
  | zero => simp [quotientEnd]
  | succ t => simp only [quotientEnd, Nat.succ_div (a:=t) (b:=p)]; omega

private theorem quotientEnd_multiple (p m : Nat) (hit : p ∣ m) :
    quotientEnd p m = m/p := by
  cases m with
  | zero => simp [quotientEnd]
  | succ t => exact (Nat.succ_div_of_dvd hit).symm

private def screened (p m : Nat) : Prop :=
  p ∣ m ∧ 2*m < p^3 ∧ 2*((m/p)%p) < p

private instance (p m : Nat) : Decidable (screened p m) := by unfold screened; infer_instance

private def faultPrefix (p x : Nat) : Nat :=
  blockCount p ((p+1)/2) (min (quotientEnd p x) ((p^2+1)/2))

private theorem faultPrefix_step (p m : Nat) (hp : 0 < p) :
    faultPrefix p (m+1) = faultPrefix p m + if screened p m then 1 else 0 := by
  unfold faultPrefix
  rw [quotientEnd_step]
  by_cases hit : p ∣ m
  · have hm := Nat.mul_div_cancel_left' hit
    have test : screened p m ↔ m/p < (p^2+1)/2 ∧ m/p%p < (p+1)/2 := by
      unfold screened
      rw [and_iff_right hit]
      conv => lhs; rw [← hm]
      exact cofactor_test p (m/p) hp
    rw [if_pos hit, quotientEnd_multiple p m hit]
    simp only [test]
    by_cases below : m/p < (p^2+1)/2
    · rw [Nat.min_eq_left (show m/p+1 ≤ (p^2+1)/2 by omega),
          Nat.min_eq_left (Nat.le_of_lt below), blockCount_succ p _ _ hp (by omega)]
      simp [below]
    · rw [Nat.min_eq_right (show (p^2+1)/2 ≤ m/p+1 by omega),
          Nat.min_eq_right (by omega)]
      simp [below]
  · have miss : ¬screened p m := fun h => hit h.1
    simp [hit, miss]

/-- Exact contribution of a fixed prime in the original integer interval, with
both the cubic cutoff and the quotient-digit screen as in the first moment. -/
theorem count_faults (p a len : Nat) (hp : 0 < p) :
    ((List.range' a len).filter (fun m => decide (screened p m))).length +
        faultPrefix p a = faultPrefix p (a+len) := by
  induction len with
  | zero => simp
  | succ n ih =>
    rw [List.range'_concat, List.filter_append, List.length_append]
    rw [show a+(n+1)=a+n+1 by omega, faultPrefix_step p (a+n) hp]
    simp only [Nat.one_mul]
    by_cases good : screened p (a+n)
    · simp [good, List.filter]
      omega
    · simp [good, List.filter, ih]

/-- The count lies on one side of its density, with sharp absolute numerator error
`h*(p-h)`; the bound is attained when the final residue equals `h`. -/
theorem block_discrepancy (p h t : Nat) (hp : 0 < p) (hh : h ≤ p) :
    h*t ≤ p*blockCount p h t ∧ p*blockCount p h t ≤ h*t+h*(p-h) := by
  let r := t%p
  have hr : r ≤ p := Nat.le_of_lt (Nat.mod_lt t hp)
  have rep : h*t = p*(t/p*h)+h*r := by
    conv => lhs; rw [← Nat.div_add_mod t p]
    simp [r, Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm]
  rw [rep]
  unfold blockCount
  rw [Nat.mul_add]
  change _ ≤ _ + p*min r h ∧ _ + p*min r h ≤ _
  by_cases small : r ≤ h
  · rw [Nat.min_eq_left small]
    have e : p*r = h*r+r*(p-h) := by
      conv => lhs; rw [← Nat.sub_add_cancel hh]
      rw [Nat.add_mul, Nat.mul_comm (p-h) r, Nat.add_comm]
    have b := Nat.mul_le_mul_right (p-h) small
    omega
  · have big : h ≤ r := by omega
    rw [Nat.min_eq_right big]
    have e : p*h = h*r+h*(p-r) := by
      conv => lhs; rw [← Nat.sub_add_cancel hr]
      rw [Nat.add_mul, Nat.mul_comm (p-r) h, Nat.mul_comm r h, Nat.add_comm]
    have b := Nat.mul_le_mul_left h (show p-r ≤ p-h by omega)
    omega

theorem interval_discrepancy (p h a len : Nat) (hp : 0 < p) (hh : h ≤ p) :
    let c := ((List.range' a len).filter (fun q => decide (q%p < h))).length
    p*c ≤ h*len+h*(p-h) ∧ h*len ≤ p*c+h*(p-h) := by
  dsimp only
  have start := block_discrepancy p h a hp hh
  have stop := block_discrepancy p h (a+len) hp hh
  rw [Nat.mul_add] at stop
  have size := congrArg (p * ·) (count_interval p h a len hp hh)
  simp only [Nat.mul_add] at size
  omega

/-- In the large-prime range, every multiple before the endpoint contributes. -/
theorem exact_large_prime_prefix (p x : Nat) (hp : 1 < p)
    (large : quotientEnd p x ≤ (p+1)/2) :
    faultPrefix p x = quotientEnd p x := by
  have sq : p ≤ p^2 := by
    rw [Nat.pow_two]
    simpa using (Nat.mul_le_mul_left p (show 1 ≤ p by omega))
  have cap : quotientEnd p x ≤ (p^2+1)/2 := by omega
  have short : quotientEnd p x < p := by omega
  unfold faultPrefix blockCount
  rw [Nat.min_eq_left cap, Nat.div_eq_of_lt short, Nat.mod_eq_of_lt short, Nat.min_eq_left large]
  simp

private def cappedEnd (p x : Nat) := min (quotientEnd p x) ((p^2+1)/2)

private theorem quotientEnd_mono {p a b : Nat} (hab : a ≤ b) :
    quotientEnd p a ≤ quotientEnd p b := by
  cases a with
  | zero => exact Nat.zero_le _
  | succ a =>
    cases b with
    | zero => omega
    | succ b =>
      exact Nat.succ_le_succ (Nat.div_le_div_right (by omega))

private theorem short_block (p h t : Nat) (hh : h < p) (ht : t ≤ h) :
    blockCount p h t = t := by
  have s : t < p := by omega
  simp [blockCount, Nat.div_eq_of_lt s, Nat.mod_eq_of_lt s, Nat.min_eq_left ht]

/-- Approximation by complete coverage or the ordinary density of digits, with
the cubic constraint enforced in the two endpoints. -/
private def mainCount (p a b : Nat) : Nat :=
  let h := (p+1)/2
  let len := cappedEnd p b - cappedEnd p a
  if cappedEnd p b ≤ h then len else h*len/p

private def errorCount (p b : Nat) : Nat :=
  if cappedEnd p b ≤ (p+1)/2 then 0 else p+1

/-- The discrepancy vanishes for primes whose quotient interval fits in the
first half-block. All other primes have additive error at most `p+1`. -/
theorem mainCount_error (p a b : Nat) (hp : 1 < p) (hab : a ≤ b) :
    let actual := faultPrefix p b - faultPrefix p a
    actual ≤ mainCount p a b + errorCount p b ∧
      mainCount p a b ≤ actual + errorCount p b := by
  let h := (p+1)/2
  let u := cappedEnd p a
  let v := cappedEnd p b
  have pos : 0 < p := by omega
  have hlt : h<p := by dsimp [h]; omega
  have uv : u ≤ v := by
    have mono := quotientEnd_mono (p:=p) hab
    dsimp [u,v,cappedEnd]
    omega
  change blockCount p h v - blockCount p h u ≤ _ ∧ _ ≤ blockCount p h v - blockCount p h u + _
  by_cases short : v ≤ h
  · rw [short_block p h v hlt short, short_block p h u hlt (Nat.le_trans uv short)]
    simp [mainCount, errorCount, short, u, v, h] at *
  · have hi : ¬cappedEnd p b ≤ (p+1)/2 := short
    simp only [mainCount, errorCount, if_neg hi]
    let len := v-u
    let c := ((List.range' u len).filter (fun q => decide (q%p<h))).length
    have ends : u+len = v := by dsimp [len]; omega
    have counted := count_interval p h u len pos (Nat.le_of_lt hlt)
    rw [ends] at counted
    have delta : blockCount p h v - blockCount p h u = c := by dsimp [c]; omega
    rw [delta]
    change c ≤ h*len/p+(p+1) ∧ h*len/p ≤ c+(p+1)
    have error := interval_discrepancy p h u len pos (Nat.le_of_lt hlt)
    change p*c ≤ h*len+h*(p-h) ∧ h*len ≤ p*c+h*(p-h) at error
    have coarse : h*(p-h) ≤ p*p :=
      Nat.mul_le_mul (Nat.le_of_lt hlt) (Nat.sub_le p h)
    have decomp := Nat.div_add_mod (h*len) p
    have rem := Nat.mod_lt (h*len) pos
    constructor
    · apply (Nat.mul_le_mul_left_iff pos).mp
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
      omega
    · apply (Nat.mul_le_mul_left_iff pos).mp
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
      omega

/-- The additive error is supported on primes in the square-root range. -/
theorem errorCount_support (p b : Nat) (large : 2*b < p^2) : errorCount p b = 0 := by
  have short : cappedEnd p b ≤ (p+1)/2 := by
    cases b with
    | zero => simp [cappedEnd, quotientEnd]
    | succ t =>
      apply Classical.byContradiction
      intro miss
      have long : (p+1)/2 ≤ t/p := by
        simp only [cappedEnd, quotientEnd] at miss
        omega
      have hl : p*((p+1)/2) ≤ t :=
        Nat.le_trans (Nat.mul_le_mul_left p long) (Nat.mul_div_le t p)
      have pp : p*p ≤ p*(2*((p+1)/2)) :=
        Nat.mul_le_mul_left p (by omega)
      have regroup : p*(2*((p+1)/2)) = 2*(p*((p+1)/2)) := by
        rw [← Nat.mul_assoc, Nat.mul_comm p 2, Nat.mul_assoc]
      rw [regroup] at pp
      rw [Nat.pow_two] at large
      omega
  simp [errorCount, short]

/-- In the large-prime band the main term is exactly the ordinary multiple
count, with no cubic cutoff or digit-density weight. -/
theorem mainCount_large (p a b : Nat) (hp : 1<p) (hab : a≤b) (large : 2*b<p^2) :
    mainCount p a b = quotientEnd p b - quotientEnd p a := by
  have noError := errorCount_support p b large
  have short : cappedEnd p b ≤ (p+1)/2 := by
    unfold errorCount at noError
    split at noError <;> omega
  have growth := Nat.mul_le_mul_left p (show 2 ≤ p by omega)
  rw [Nat.mul_comm p 2, ← Nat.pow_two] at growth
  have cap : (p+1)/2 < (p^2+1)/2 := by omega
  have ub : quotientEnd p b ≤ (p+1)/2 := by
    unfold cappedEnd at short
    omega
  have ua := quotientEnd_mono (p:=p) hab
  unfold mainCount
  rw [if_pos short]
  unfold cappedEnd
  rw [Nat.min_eq_left (show quotientEnd p b ≤ (p^2+1)/2 by omega),
      Nat.min_eq_left (show quotientEnd p a ≤ (p^2+1)/2 by omega)]

end FaultBlocks396

namespace FaultBlocks396
open Finset

private def momentPrimes (b : ℕ) : Finset ℕ := (Finset.range b).filter (fun p => Nat.Prime p ∧ 34 < p)

private def momentFaults (m : ℕ) := m.primeFactors.filter
  (fun p => 34 < p ∧ 2*m < p^3 ∧ 2*((m/p)%p) < p)

private theorem row (m b : ℕ) (hm : 0 < m) (hb : m < b) :
    momentFaults m = (momentPrimes b).filter (fun p => screened p m) := by
  apply Finset.ext
  intro p
  constructor
  · intro found
    obtain ⟨factor, ht, hc, digit⟩ := Finset.mem_filter.mp found
    obtain ⟨prime, divides, _⟩ := Nat.mem_primeFactors.mp factor
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((Nat.le_of_dvd hm divides).trans_lt hb),
      prime, ht⟩, divides, hc, digit⟩
  · intro found
    obtain ⟨small, divides, hc, digit⟩ := Finset.mem_filter.mp found
    obtain ⟨_, prime, ht⟩ := Finset.mem_filter.mp small
    exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨prime, divides, Nat.ne_of_gt hm⟩,
      ht, hc, digit⟩

private theorem column (p a b : ℕ) (hp : 0 < p) (hab : a ≤ b) :
    ((Ico a b).filter (fun m => screened p m)).card = faultPrefix p b - faultPrefix p a := by
  have c := count_faults p a (b-a) hp
  rw [show a+(b-a)=b by omega] at c
  exact Nat.eq_sub_of_add_eq c

/-- Exact reduction of the organizer's whole moment, for any positive integer
interval, to one explicit quotient/remainder expression at each prime. -/
theorem first_moment_formula (a b : ℕ) (ha : 0<a) (hab : a≤b) :
    (∑ m ∈ Ico a b, (momentFaults m).card) =
      ∑ p ∈ momentPrimes b, (faultPrefix p b - faultPrefix p a) := by
  calc
    _ = ∑ m ∈ Ico a b, ∑ p ∈ momentPrimes b, if screened p m then 1 else 0 := by
      apply sum_congr rfl
      intro m hm
      obtain ⟨lo,hi⟩ := mem_Ico.mp hm
      rw [row m b (ha.trans_le lo) hi, card_filter]
    _ = ∑ p ∈ momentPrimes b, ∑ m ∈ Ico a b, if screened p m then 1 else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro p hp
      rw [← card_filter, column p a b (mem_filter.mp hp).2.1.pos hab]

private def totalFaults (a b : ℕ) := ∑ m ∈ Ico a b, (momentFaults m).card

private def totalMain (a b : ℕ) := ∑ p ∈ momentPrimes b, mainCount p a b

private def totalRootError (b : ℕ) :=
  ∑ p ∈ (momentPrimes b).filter (fun p => p^2 ≤ 2*b), (p+1)

private def mediumBandMain (a b : ℕ) :=
  ∑ p ∈ (momentPrimes b).filter (fun p => p^2 ≤ 2*b), mainCount p a b

private def largeBandMain (a b : ℕ) :=
  ∑ p ∈ (momentPrimes b).filter (fun p => 2*b < p^2), (quotientEnd p b - quotientEnd p a)

theorem totalMain_bands (a b : ℕ) (hab : a≤b) :
    totalMain a b = mediumBandMain a b + largeBandMain a b := by
  unfold totalMain mediumBandMain largeBandMain
  rw [sum_filter, sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro p hp
  by_cases low : p^2 ≤ 2*b
  · simp [low, Nat.not_lt.mpr low]
  · have high : 2*b < p^2 := by omega
    simp [low, high, mainCount_large p a b (mem_filter.mp hp).2.1.one_lt hab high]

private theorem sum_error_le (b : ℕ) :
    ∑ p ∈ momentPrimes b, errorCount p b ≤ totalRootError b := by
  unfold totalRootError
  rw [sum_filter]
  apply sum_le_sum
  intro p _
  by_cases small : p^2 ≤ 2*b
  · simp only [small, if_true, errorCount]
    split <;> omega
  · rw [if_neg small, errorCount_support p b (by omega)]

/-- All digit tests and all prime factorization calls disappear from the main
term. The residual is bounded by the weighted prime count through sqrt(2b). -/
theorem first_moment_main_error (a b : ℕ) (ha : 0<a) (hab : a≤b) :
    totalFaults a b ≤ totalMain a b + totalRootError b ∧
      totalMain a b ≤ totalFaults a b + totalRootError b := by
  unfold totalFaults totalMain
  rw [first_moment_formula a b ha hab]
  constructor
  · refine le_trans (sum_le_sum (f:=fun p => faultPrefix p b - faultPrefix p a)
      (g:=fun p => mainCount p a b + errorCount p b) (fun p hp => ?_)) ?_
    · exact (mainCount_error p a b (mem_filter.mp hp).2.1.one_lt hab).1
    · rw [sum_add_distrib]
      exact Nat.add_le_add_left (sum_error_le b) _
  · refine le_trans (sum_le_sum (f:=fun p => mainCount p a b)
      (g:=fun p => faultPrefix p b - faultPrefix p a + errorCount p b) (fun p hp => ?_)) ?_
    · exact (mainCount_error p a b (mem_filter.mp hp).2.1.one_lt hab).2
    · rw [sum_add_distrib]
      exact Nat.add_le_add_left (sum_error_le b) _

end FaultBlocks396

namespace FaultBlocks396
open Filter Finset Real
open scoped Topology

private theorem totalRootError_le (b : ℕ) (y : ℝ) (hy : 0 ≤ y) (hb : 2*(b:ℝ) ≤ y^2) :
    (totalRootError b : ℝ) ≤ (⌊y⌋₊.primeCounting : ℝ)*(y+1) := by
  let S := (momentPrimes b).filter (fun p => p^2 ≤ 2*b)
  have prime {p} (hp : p∈S) : p.Prime :=
    (mem_filter.mp (mem_filter.mp hp).1).2.1
  have upper {p} (hp : p∈S) : (p:ℝ) ≤ y := by
    have cast : (p:ℝ)^2 ≤ 2*(b:ℝ) := by exact_mod_cast (mem_filter.mp hp).2
    exact (sq_le_sq₀ (by positivity) hy).mp (cast.trans hb)
  have sub : S ⊆ Nat.primesLE ⌊y⌋₊ := by
    intro p hp
    exact Nat.mem_primesLE.mpr ⟨Nat.le_floor (upper hp), prime hp⟩
  have count : S.card ≤ ⌊y⌋₊.primeCounting := by
    simpa only [Nat.primesLE_card_eq_primeCounting] using card_le_card sub
  change ((∑ p ∈ S, (p+1) : ℕ) : ℝ) ≤ _
  push_cast
  calc
    _ ≤ ∑ _p ∈ S, (y+1) := sum_le_sum (fun p hp => by linarith [upper hp])
    _ = S.card*(y+1) := by simp [mul_add]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast count) (by linarith)

/-- The second residual estimate follows from Mathlib's Chebyshev bound. -/
theorem rootError_tendsto :
    Tendsto (fun k : ℕ => (totalRootError (2*2^k) : ℝ) / (2:ℝ)^k) atTop (𝓝 0) := by
  let n (k : ℕ) := (2:ℝ)^k
  let y (k : ℕ) := 2*√(n k)
  let C := log 4 + 1
  have hn : Tendsto n atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hy : Tendsto y atTop atTop := tendsto_atTop_mono
    (fun k => show √(n k) ≤ 2*√(n k) by linarith [sqrt_nonneg (n k)])
    (tendsto_sqrt_atTop.comp hn)
  have small : Tendsto (fun k => (8*C)/log (y k)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_log_atTop.comp hy)
  refine squeeze_zero' (Eventually.of_forall (fun k => by positivity)) ?_ small
  filter_upwards [hy.eventually (Chebyshev.eventually_primeCounting_le (by norm_num : (0:ℝ)<1)),
    hy.eventually (eventually_gt_atTop 1)] with k prime one
  have npos : 0 < n k := by dsimp [n]; positivity
  have ysq : (y k)^2 = 4*n k := by
    dsimp [y]
    nlinarith [sq_sqrt npos.le]
  have ly := log_pos one
  have cpos : 0 ≤ C := by dsimp [C]; positivity
  have hb : 2*((2*2^k : ℕ):ℝ) ≤ (y k)^2 := by
    push_cast
    rw [ysq]
    dsimp [n]
    ring_nf
    exact le_rfl
  have bound := totalRootError_le (2*2^k) (y k) (by linarith) hb
  change (⌊y k⌋₊.primeCounting : ℝ) ≤ C * y k / log (y k) at prime
  change (totalRootError (2*2^k) : ℝ) / n k ≤ 8*C/log (y k)
  apply (div_le_iff₀ npos).mpr
  calc
    _ ≤ (⌊y k⌋₊.primeCounting : ℝ) * (y k+1) := bound
    _ ≤ (C*y k/log (y k)) * (y k+1) :=
      mul_le_mul_of_nonneg_right prime (by linarith)
    _ ≤ (C*y k/log (y k)) * (2*y k) :=
      mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (mul_nonneg cpos (by linarith)) ly.le)
    _ = (8*C/log (y k))*n k := by field_simp; nlinarith [congrArg (C * ·) ysq]

end FaultBlocks396

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1

open Filter Topology FaultBlocks396

/-- The medium-prime band has half the harmonic prime weight between the cubic
and square-root scales. The integer weight incorporates both endpoints. -/
def H1 : Prop :=
  let Q (p t : ℕ) := match t with | 0 => 0 | s+1 => s/p+1
  let U (p t : ℕ) := min (Q p t) ((p^2+1)/2)
  Tendsto (fun k : ℕ =>
    let a := 2^k-17
    let b := 2*2^k
    let P := (Finset.range b).filter (fun p => Nat.Prime p ∧ 34<p)
    ((∑ p ∈ P.filter (fun p => p^2 ≤ 2*b),
       let h := (p+1)/2
       let len := U p b - U p a
       if U p b ≤ h then len else h*len/p : ℕ) : ℝ) / (2:ℝ)^k)
    atTop (𝓝 (Real.log (3/2)/2))

/-- Above the square-root band all multiples contribute, so the only weights
are the ordinary counts of multiples in the integer interval. -/
def H2 : Prop :=
  let Q (p t : ℕ) := match t with | 0 => 0 | s+1 => s/p+1
  Tendsto (fun k : ℕ =>
    let a := 2^k-17
    let b := 2*2^k
    let P := (Finset.range b).filter (fun p => Nat.Prime p ∧ 34<p)
    ((∑ p ∈ P.filter (fun p => 2*b < p^2), (Q p b - Q p a) : ℕ) : ℝ) / (2:ℝ)^k)
    atTop (𝓝 (Real.log 2))

theorem main : H1 → H2 →
    OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro mid big
  change Tendsto (fun k : ℕ => (mediumBandMain (2^k-17) (2*2^k) : ℝ) / (2:ℝ)^k)
    atTop (𝓝 (Real.log (3/2)/2)) at mid
  change Tendsto (fun k : ℕ => (largeBandMain (2^k-17) (2*2^k) : ℝ) / (2:ℝ)^k)
    atTop (𝓝 (Real.log 2)) at big
  have density : Tendsto (fun k : ℕ => (totalMain (2^k-17) (2*2^k) : ℝ) / (2:ℝ)^k)
      atTop (𝓝 (Real.log (3/2)/2+Real.log 2)) := by
    apply (mid.add big).congr'
    filter_upwards [] with k
    rw [← add_div, totalMain_bands _ _ (by omega), Nat.cast_add]
  have error := rootError_tendsto
  change Tendsto (fun k : ℕ => (totalFaults (2^k-17) (2*2^k) : ℝ) / (2:ℝ)^k)
    atTop (𝓝 (Real.log (3/2)/2+Real.log 2))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa only [sub_zero] using density.sub error)
      (by simpa only [add_zero] using density.add error)
  all_goals
    filter_upwards [eventually_ge_atTop 5] with k hk
    have large : 17 < 2^k := lt_of_lt_of_le (by decide : 17 < (2:ℕ)^5)
      (Nat.pow_le_pow_right (by decide) hk)
    have bounds := first_moment_main_error (2^k-17) (2*2^k) (by omega) (by omega)
    obtain ⟨above, below⟩ := bounds
    have pos : (0:ℝ) < (2:ℝ)^k := by positivity
  · change _ / _ - _ / _ ≤ _ / _
    rw [← sub_div]
    apply (div_le_div_iff_of_pos_right pos).mpr
    have cast : (totalMain (2^k-17) (2*2^k) : ℝ) ≤
        (totalFaults (2^k-17) (2*2^k) : ℝ) + (totalRootError (2*2^k) : ℝ) := by
      exact_mod_cast below
    linarith
  · change _ / _ ≤ _ / _ + _ / _
    rw [← add_div]
    apply (div_le_div_iff_of_pos_right pos).mpr
    exact_mod_cast above

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
