import OMAStatements.S_oeis_a130095

/-!
A130095, Peter Bala's Fibonacci divisor sum. First proof #14754, statement #12250.
The proper-divisor terms fit inside the sum of the odd-indexed Fibonacci
numbers through the half-index. The doubling identity then bounds their
relative contribution by a single reciprocal Fibonacci number.
-/

open Nat Finset Filter Topology OMA.S_oeis_a130095
open scoped goldenRatio

private def remainder (n : ℕ) := ∑ d ∈ (n+1).properDivisors, fib (2*d-1)

private lemma split_term (n : ℕ) : term (n+1) = fib (2*n+1) + remainder n := by
  unfold term remainder
  rw [← insert_self_properDivisors (Nat.succ_ne_zero n), sum_insert self_notMem_properDivisors,
    show 2*(n+1)-1 = 2*n+1 by omega]

private lemma odd_sum (m : ℕ) : ∑ d ∈ range (m+1), fib (2*d-1) = fib (2*m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih, show 2*(m+1)-1 = 2*m+1 by omega,
      show 2*(m+1) = 2*m+2 by omega, fib_add_two]

private lemma remainder_le (n : ℕ) : remainder n ≤ fib (n+1) := by
  have sub : (n+1).properDivisors ⊆ range ((n+1)/2+1) := by
    intro d hd
    obtain ⟨hdvd,hlt⟩ := mem_properDivisors.mp hd
    obtain ⟨j,hj⟩ := hdvd
    have hj2 : 2 ≤ j := by
      by_contra! h
      interval_cases j <;> simp_all
    have := Nat.mul_le_mul_left d hj2
    exact mem_range.mpr (by omega)
  calc
    remainder n ≤ ∑ d ∈ range ((n+1)/2+1), fib (2*d-1) := sum_le_sum_of_subset sub
    _ = _ := odd_sum _
    _ ≤ _ := fib_mono (by omega)

private noncomputable def scaled (n : ℕ) : ℝ := (term (n+1) : ℝ) / fib (2*n+1)

private lemma tends_one : Tendsto scaled atTop (𝓝 1) := by
  have grow : Tendsto (fun n : ℕ => (fib (n+1) : ℝ)) atTop atTop := by
    apply tendsto_natCast_atTop_atTop.comp
    exact (tendsto_add_atTop_iff_nat 1).mp fib_add_two_strictMono.tendsto_atTop
  have err : Tendsto (fun n : ℕ => (remainder n : ℝ) / fib (2*n+1)) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => by positivity) _ (tendsto_inv_atTop_zero.comp grow)
    intro n
    have h : (0 : ℝ) < fib (n+1) := by exact_mod_cast fib_pos.mpr (by omega : 0<n+1)
    rw [fib_two_mul_add_one]
    push_cast
    rw [div_le_iff₀ (by positivity)]
    calc
      (remainder n : ℝ) ≤ fib (n+1) := by exact_mod_cast remainder_le n
      _ = (fib (n+1) : ℝ)⁻¹ * (fib (n+1) : ℝ)^2 := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (inv_nonneg.mpr h.le)
  convert (tendsto_const_nhds (x := (1 : ℝ))).add err using 1
  · ext n
    have h := (fib_pos.mpr (by omega : 0<2*n+1)).ne'
    simp [scaled, split_term, add_div, h]
  · norm_num

theorem OMA.solution : type_of% @OMA.S_oeis_a130095.main := by
  apply (tendsto_add_atTop_iff_nat 2).mp
  have indices : Tendsto (fun n : ℕ => 2*n+1) atTop atTop :=
    (strictMono_nat_of_lt_succ fun n => by change 2*n+1 < 2*(n+1)+1; omega).tendsto_atTop
  have ratio := (tendsto_fib_succ_div_fib_atTop.comp indices).add_const 1
  have h := ((tends_one.comp (tendsto_add_atTop_nat 1)).div tends_one one_ne_zero).mul ratio
  rw [div_one, one_mul, ← Real.goldenRatio_sq] at h
  apply h.congr
  intro n
  have hf := (fib_pos.mpr (by omega : 0<2*n+1)).ne'
  have hg := (fib_pos.mpr (by omega : 0<2*(n+1)+1)).ne'
  change scaled (n+1) / scaled n * ((fib (2*n+1+1) : ℝ)/fib (2*n+1)+1) = _
  simp only [scaled, show n+2-1 = n+1 by omega]
  have ht : term (n+1) ≠ 0 := by rw [split_term]; omega
  field_simp [hf,hg,ht]
  rw [show 2*(n+1)+1 = 2*n+1+2 by omega, @fib_add_two (2*n+1)]
  push_cast
  ring
