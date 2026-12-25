import OMAStatements.S_mo_462587
import Mathlib
namespace OMA.P_mo_462587
open OMA.S_mo_462587

instance instDomR : IsDomain R := NoZeroDivisors.to_isDomain _

lemma X_ne (i : Bool) : (MvPowerSeries.X i : R) ≠ 0 := by
  intro h
  have := congrArg (MvPowerSeries.coeff (Finsupp.single i 1)) h
  simp [MvPowerSeries.coeff_X] at this

lemma t_ne : t ≠ 0 := by
  unfold t x y
  exact mul_ne_zero (X_ne _) (X_ne _)

lemma cc_t : MvPowerSeries.constantCoeff t = 0 := by
  simp [t, x, y]

end OMA.P_mo_462587

open OMA.S_mo_462587 in
/-- R is a domain and t = xy ≠ 0 has zero constant term: cancel t, and a*b ≡ t*(1+…) mod t²
would force 1 to have zero constant term; nilpotency and specialization are direct. -/
theorem OMA.solution : type_of% @OMA.S_mo_462587.main := by
  have ht := OMA.P_mo_462587.t_ne
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro f
    rw [pow_two]
    exact mul_dvd_mul_iff_left ht
  · rintro a b ⟨a', ha⟩ ⟨b', hb⟩ ⟨m, hm⟩
    have ea : a = x + t * a' := by rw [← ha]; ring
    have eb : b = y + t * b' := by rw [← hb]; ring
    have key : t * (1 + x * b' + y * a') = t * (t * m - t * a' * b') := by
      have : a * b = t * (1 + x * b' + y * a') + t * (t * a' * b') := by
        rw [ea, eb]; unfold t; ring
      linear_combination hm - this
    have h2 := mul_left_cancel₀ ht key
    have h3 := congrArg MvPowerSeries.constantCoeff h2
    simp [OMA.P_mo_462587.cc_t, x, y] at h3
  · intro A _ e he n hn
    exact pow_eq_zero_of_le hn he
  · intro A L _ r u hu label special hl n m hn hm
    rw [hl, hl, map_pow, map_pow, hu, zero_pow hn.ne', zero_pow hm.ne']
