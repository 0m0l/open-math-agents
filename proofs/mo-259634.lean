import OMAStatements.S_mo_259634
import Mathlib

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_259634.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro d g R hd hrh
    constructor
    · intro hdeg
      constructor <;> omega
    · rintro ⟨hR, hg⟩
      omega
  · intro K _ h2 P hdeg hsep
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro x y hy
      by_contra h
      push Not at h
      obtain ⟨hy0, hdx0⟩ := h
      rw [hy0, zero_pow (by norm_num)] at hy
      have hroot : P.eval x = 0 := hy.symm
      obtain ⟨a, b, hab⟩ := hsep
      have hev := congrArg (Polynomial.eval x) hab
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one, hroot, hdx0,
        mul_zero, add_zero] at hev
      exact absurd hev zero_ne_one
    · intro u hu
      rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, Finset.mul_sum]
      have hrev_le : P.reverse.natDegree ≤ 8 :=
        Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi => by
          rw [Polynomial.coeff_reverse, hdeg]
          change P.coeff (if i ≤ 8 then 8 - i else i) = 0
          rw [if_neg (by omega)]
          exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have hsum_eq : ∑ i ∈ Finset.range (P.reverse.natDegree + 1), P.reverse.coeff i * u ^ i =
          ∑ i ∈ Finset.range 9, P.reverse.coeff i * u ^ i := by
        apply Finset.sum_subset (Finset.range_mono (by omega))
        intro i _ hi
        have hgt : P.reverse.natDegree < i := by simp only [Finset.mem_range, not_lt] at hi; omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, zero_mul]
      rw [hsum_eq, ← hdeg]
      rw [show P.natDegree + 1 = 9 by omega]
      rw [← Finset.sum_range_reflect (fun i => P.reverse.coeff i * u ^ i) 9]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi_le : i ≤ 8 := by simp only [Finset.mem_range] at hi; omega
      have hcoeff : P.reverse.coeff (8 - i) = P.coeff i := by
        rw [Polynomial.coeff_reverse, hdeg]
        change P.coeff (if 8 - i ≤ 8 then 8 - (8 - i) else 8 - i) = P.coeff i
        rw [if_pos (by omega), show 8 - (8 - i) = i by omega]
      rw [hdeg]
      change u ^ 8 * (P.coeff i * u⁻¹ ^ i) = P.reverse.coeff (9 - 1 - i) * u ^ (9 - 1 - i)
      rw [show 9 - 1 - i = 8 - i by omega, hcoeff]
      have hpow : u ^ 8 = u ^ (8 - i) * u ^ i := by
        rw [← pow_add, show 8 - i + i = 8 by omega]
      rw [hpow, inv_pow]
      have hui : u ^ i ≠ 0 := pow_ne_zero i hu
      field_simp [hui]
    · rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_reverse, hdeg]
      change P.coeff (if 0 ≤ 8 then 8 - 0 else 0) = P.leadingCoeff
      simp [Polynomial.leadingCoeff, hdeg]
    · exact Polynomial.leadingCoeff_ne_zero.mpr fun h0 => by rw [h0, Polynomial.natDegree_zero] at hdeg; omega
    · intro k hk
      exact ⟨2 - k, by omega⟩
  · intro g hg
    refine ⟨by omega, fun k hk => ⟨g - 1 - k, by omega⟩⟩
  · intro K _ h2 h3
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro u v w; unfold OMA.S_mo_259634.quadFam; simp; ring
    · intro a b c h
      have h10 := h 1 0
      have h01 := h 0 1
      have h11 := h 1 1
      simp only [one_pow, zero_pow (by norm_num : 2 ≠ 0), mul_one, mul_zero, add_zero, zero_add] at h10 h01 h11
      refine ⟨h10, ?_, h01⟩
      linear_combination h11 - h10 - h01
    · intro u v w hne ⟨hu, hv, hw⟩
      have h6 : (6 : K) ≠ 0 := by
        have : (6 : K) = 2 * 3 := by norm_num
        rw [this]; exact mul_ne_zero h2 h3
      have hu0 : u = 0 := by
        have : u ^ 5 = 0 := mul_left_cancel₀ h6 (by simpa using hu)
        exact eq_zero_of_pow_eq_zero this
      have hv0 : v = 0 := by
        have : v ^ 5 = 0 := mul_left_cancel₀ h6 (by simpa using hv)
        exact eq_zero_of_pow_eq_zero this
      have hw0 : w = 0 := by
        have : w ^ 2 = 0 := mul_left_cancel₀ h3 (by simpa using hw)
        exact eq_zero_of_pow_eq_zero this
      rcases hne with h | h | h
      · exact h hu0
      · exact h hv0
      · exact h hw0
    · norm_num
  · intro K _ h2 h3
    refine ⟨?_, ?_, ?_⟩
    · intro lam x hx
      unfold OMA.S_mo_259634.quadFam at hx
      exact sub_eq_zero.mp hx
    · intro s0 s1 t0 t1
      simp [OMA.S_mo_259634.quadFam]
      field_simp [h2]; ring
    · intro s0 s1 t0 t1 hs ht ⟨hds0, hds1, hdt0, hdt1, hF⟩
      have hst0 : t0 ^ 3 + t1 ^ 3 = 0 ∨ s0 = 0 := by
        have h := mul_eq_zero.mp hds0
        rcases h with h | h
        · right
          have : s0 ^ 2 = 0 := mul_left_cancel₀ h3 (by simpa using h)
          exact eq_zero_of_pow_eq_zero this
        · left; exact h
      have hst1 : t1 ^ 3 - t0 ^ 3 = 0 ∨ s1 = 0 := by
        have h := mul_eq_zero.mp hds1
        rcases h with h | h
        · right
          have : s1 ^ 2 = 0 := mul_left_cancel₀ h3 (by simpa using h)
          exact eq_zero_of_pow_eq_zero this
        · left; exact h
      have hts0 : s0 ^ 3 - s1 ^ 3 = 0 ∨ t0 = 0 := by
        have h := mul_eq_zero.mp hdt0
        rcases h with h | h
        · right
          have : t0 ^ 2 = 0 := mul_left_cancel₀ h3 (by simpa using h)
          exact eq_zero_of_pow_eq_zero this
        · left; exact h
      have hts1 : s0 ^ 3 + s1 ^ 3 = 0 ∨ t1 = 0 := by
        have h := mul_eq_zero.mp hdt1
        rcases h with h | h
        · right
          have : t1 ^ 2 = 0 := mul_left_cancel₀ h3 (by simpa using h)
          exact eq_zero_of_pow_eq_zero this
        · left; exact h
      by_cases hs0 : s0 = 0
      · have hs1 : s1 ≠ 0 := hs.resolve_left (not_not.mpr hs0)
        have hdiff : t1 ^ 3 - t0 ^ 3 = 0 := hst1.resolve_right hs1
        have ht1 : t1 = 0 := hts1.resolve_left fun h => hs1 (eq_zero_of_pow_eq_zero (by rw [hs0, zero_pow (by norm_num), zero_add] at h; exact h))
        have ht0 : t0 = 0 := eq_zero_of_pow_eq_zero (by
          rw [ht1, zero_pow (by norm_num), zero_sub, neg_eq_zero] at hdiff; exact hdiff)
        exact ht.elim (fun h => h ht0) (fun h => h ht1)
      · by_cases hs1 : s1 = 0
        · have hsum : t0 ^ 3 + t1 ^ 3 = 0 := hst0.resolve_right hs0
          have ht0 : t0 = 0 := hts0.resolve_left fun h => hs0 (eq_zero_of_pow_eq_zero (by rw [hs1, zero_pow (by norm_num), sub_zero] at h; exact h))
          have ht1 : t1 = 0 := eq_zero_of_pow_eq_zero (by rw [ht0, zero_pow (by norm_num), zero_add] at hsum; exact hsum)
          exact ht.elim (fun h => h ht0) (fun h => h ht1)
        · have hsum : t0 ^ 3 + t1 ^ 3 = 0 := hst0.resolve_right hs0
          have hdiff : t1 ^ 3 - t0 ^ 3 = 0 := hst1.resolve_right hs1
          have ht1_3 : (2 : K) * t1 ^ 3 = 0 := by linear_combination hsum + hdiff
          have ht1 : t1 = 0 := eq_zero_of_pow_eq_zero (mul_left_cancel₀ h2 (by rw [mul_zero]; exact ht1_3))
          have ht0 : t0 = 0 := eq_zero_of_pow_eq_zero (by rw [ht1, zero_pow (by norm_num), add_zero] at hsum; exact hsum)
          exact ht.elim (fun h => h ht0) (fun h => h ht1)
  · decide
