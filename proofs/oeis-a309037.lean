import OMAStatements.S_oeis_a309037
import Mathlib

open OMA.S_oeis_a309037 PowerSeries Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a309037.main := by
  have t j m : ∑ k ∈ range m, (2:ℚ)^k*10^(j+m-k) = 5/4*10^j*(10^m-2^m) := by
    induction m <;> simp [sum_range_succ', pow_succ', mul_assoc, ← mul_sum, ← add_assoc, *]
    ring
  refine have h := ?_; ⟨?_, h, ?_⟩
  · rintro (_ | m) _
    · grind
    simp [a, mul_sub, mul_add, two_mul m, pow_succ', mul_assoc, ← mul_sum, t, ← mul_pow, geom_sum_eq]
    ring_nf
    norm_num [← mul_pow]
  · ext (_ | _ | _ | _ | n) <;> simp [mul_sub, mul_add, ← mul_assoc, ← map_ofNat C] <;> grind
  · rintro (_ | _ | _ | _ | n) _ <;> qify <;> grind
