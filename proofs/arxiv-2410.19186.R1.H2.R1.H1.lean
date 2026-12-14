import OMAReductions.R_arxiv_2410_19186_R1_H2_R1

open Polynomial

namespace P22B

theorem key_dvd (n d D N : ℂ[X]) (hc : IsCoprime n d) (hd : d ≠ 0) (hD : D ≠ 0)
    (hE : derivative n * d - n * derivative d ≠ 0)
    (h : (derivative n * d - n * derivative d) * D = N * d ^ 2) : d ∣ D := by
  classical
  rw [IsAlgClosed.dvd_iff_roots_le_roots hd hD, Multiset.le_iff_count]
  intro a
  simp only [count_roots]
  by_cases ha : d.IsRoot a
  swap
  · rw [rootMultiplicity_eq_zero ha]; exact Nat.zero_le _
  have he1 : 1 ≤ d.rootMultiplicity a := (rootMultiplicity_pos hd).2 ha
  have hna : ¬ n.IsRoot a := by
    intro hn
    obtain ⟨u, v, huv⟩ := hc
    have h1 := congrArg (fun p => p.eval a) huv
    simp only [eval_add, eval_mul, eval_one] at h1
    rw [hn.eq_zero, ha.eq_zero] at h1
    simp at h1
  have hdd : derivative d ≠ 0 := by
    intro h0
    have hc0 := eq_C_of_derivative_eq_zero h0
    rw [hc0] at ha hd
    simp only [IsRoot, eval_C] at ha
    exact hd (by rw [ha, C_0])
  have hmd' : (derivative d).rootMultiplicity a = d.rootMultiplicity a - 1 :=
    derivative_rootMultiplicity_of_root ha
  have hn0 : n ≠ 0 := fun h0 => hna (by rw [h0]; exact eval_zero)
  have hnd' : n * derivative d ≠ 0 := mul_ne_zero hn0 hdd
  have hmn : n.rootMultiplicity a = 0 := rootMultiplicity_eq_zero hna
  have hmnd' : (n * derivative d).rootMultiplicity a = d.rootMultiplicity a - 1 := by
    rw [rootMultiplicity_mul hnd', hmn, hmd', zero_add]
  have hEle : (derivative n * d - n * derivative d).rootMultiplicity a ≤ d.rootMultiplicity a - 1 := by
    by_contra hlt
    push Not at hlt
    have h1 : (X - C a) ^ d.rootMultiplicity a ∣ derivative n * d - n * derivative d :=
      (le_rootMultiplicity_iff hE).1 (by omega)
    have h2 : (X - C a) ^ d.rootMultiplicity a ∣ derivative n * d :=
      dvd_mul_of_dvd_right ((le_rootMultiplicity_iff hd).1 le_rfl) _
    have h3 : (X - C a) ^ d.rootMultiplicity a ∣ n * derivative d := by
      have e : n * derivative d = derivative n * d - (derivative n * d - n * derivative d) := by ring
      rw [e]; exact dvd_sub h2 h1
    have := (le_rootMultiplicity_iff hnd').2 h3
    omega
  have hED : (derivative n * d - n * derivative d) * D ≠ 0 := mul_ne_zero hE hD
  have hm : ((derivative n * d - n * derivative d) * D).rootMultiplicity a =
      (N * d ^ 2).rootMultiplicity a := by rw [h]
  rw [rootMultiplicity_mul hED] at hm
  rw [h] at hED
  rw [rootMultiplicity_mul hED, pow_two, rootMultiplicity_mul (mul_ne_zero hd hd)] at hm
  omega

theorem coeffE (n d : ℂ[X]) (hm : d.Monic) (hab : d.natDegree < n.natDegree) :
    (derivative n * d - n * derivative d).coeff (n.natDegree - 1 + d.natDegree) =
      n.leadingCoeff * ((n.natDegree : ℂ) - d.natDegree) := by
  have ha1 : 1 ≤ n.natDegree := by omega
  rw [coeff_sub]
  have h1 : (derivative n * d).coeff (n.natDegree - 1 + d.natDegree) = n.leadingCoeff * n.natDegree := by
    rw [coeff_mul_add_eq_of_natDegree_le (natDegree_derivative_le n) le_rfl, coeff_derivative,
      hm.coeff_natDegree, Nat.sub_add_cancel ha1]
    have : ((n.natDegree - 1 : ℕ) : ℂ) + 1 = n.natDegree := by
      rw [← Nat.cast_add_one, Nat.sub_add_cancel ha1]
    rw [this, mul_one]
    rfl
  have h2 : (n * derivative d).coeff (n.natDegree - 1 + d.natDegree) = n.leadingCoeff * d.natDegree := by
    rcases Nat.eq_zero_or_pos d.natDegree with hb | hb
    · have hd1 : d = 1 := hm.natDegree_eq_zero.1 hb
      rw [hd1, derivative_one, mul_zero, coeff_zero]
      simp
    · have e : n.natDegree - 1 + d.natDegree = n.natDegree + (d.natDegree - 1) := by omega
      rw [e, coeff_mul_add_eq_of_natDegree_le le_rfl (natDegree_derivative_le d), coeff_derivative,
        Nat.sub_add_cancel hb, hm.coeff_natDegree]
      have : ((d.natDegree - 1 : ℕ) : ℂ) + 1 = d.natDegree := by
        rw [← Nat.cast_add_one, Nat.sub_add_cancel hb]
      rw [this, one_mul]
      rfl
  rw [h1, h2, mul_sub]

end P22B

theorem OMA.solution : OMA.R_arxiv_2410_19186_R1_H2_R1.H1 := by
  intro f P Q hQ hf
  classical
  by_cases hN : f.num = 0
  · refine ⟨0, by simp, ?_⟩
    rw [hN]; simp
  have hgd : (algebraMap ℂ[X] (RatFunc ℂ) P / algebraMap ℂ[X] (RatFunc ℂ) Q).num * Q =
      P * (algebraMap ℂ[X] (RatFunc ℂ) P / algebraMap ℂ[X] (RatFunc ℂ) Q).denom :=
    (RatFunc.num_mul_eq_mul_denom_iff hQ).2 rfl
  have hc := RatFunc.isCoprime_num_denom
    (algebraMap ℂ[X] (RatFunc ℂ) P / algebraMap ℂ[X] (RatFunc ℂ) Q)
  have hm := RatFunc.monic_denom
    (algebraMap ℂ[X] (RatFunc ℂ) P / algebraMap ℂ[X] (RatFunc ℂ) Q)
  have hd := RatFunc.denom_ne_zero
    (algebraMap ℂ[X] (RatFunc ℂ) P / algebraMap ℂ[X] (RatFunc ℂ) Q)
  generalize (algebraMap ℂ[X] (RatFunc ℂ) P / algebraMap ℂ[X] (RatFunc ℂ) Q).num = n at hgd hc
  generalize (algebraMap ℂ[X] (RatFunc ℂ) P / algebraMap ℂ[X] (RatFunc ℂ) Q).denom = d at hgd hc hm hd
  have hD : f.denom ≠ 0 := RatFunc.denom_ne_zero f
  have hfN : f * algebraMap ℂ[X] (RatFunc ℂ) f.denom = algebraMap ℂ[X] (RatFunc ℂ) f.num := by
    rw [eq_comm, ← div_eq_iff (RatFunc.algebraMap_ne_zero hD)]
    exact RatFunc.num_div_denom f
  have hfD : (P.derivative * Q - P * Q.derivative) * f.denom = f.num * Q ^ 2 := by
    apply RatFunc.algebraMap_injective ℂ
    rw [map_mul, map_mul, hf, mul_right_comm, hfN]
  have hder : derivative P * d + P * derivative d = derivative n * Q + n * derivative Q := by
    have := congrArg derivative hgd
    simp only [derivative_mul] at this
    rw [this]
  have hE0 : (P.derivative * Q - P * Q.derivative) * d ^ 2 =
      (derivative n * d - n * derivative d) * Q ^ 2 := by
    linear_combination (Q * d) * hder + (derivative Q * d + derivative d * Q) * hgd
  have hEDN : (derivative n * d - n * derivative d) * f.denom = f.num * d ^ 2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hQ)
    linear_combination d ^ 2 * hfD - f.denom * hE0
  have hE : derivative n * d - n * derivative d ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hEDN
    exact hN (by
      rcases mul_eq_zero.1 hEDN.symm with h | h
      · exact h
      · exact absurd (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h) hd)
  obtain ⟨q, hq⟩ := P22B.key_dvd n d f.denom f.num hc hd hD hE hEDN
  have hq0 : q ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hq
    exact hD hq
  have hEq : (derivative n * d - n * derivative d) * q = f.num * d := by
    apply mul_left_cancel₀ hd
    rw [hq] at hEDN
    linear_combination hEDN
  refine ⟨n * q, ?_, ?_⟩
  · have hDdeg : f.denom.natDegree = d.natDegree + q.natDegree := by
      rw [hq, natDegree_mul hd hq0]
    by_cases hab : n.natDegree ≤ d.natDegree
    · exact le_trans natDegree_mul_le (le_trans (by omega) (le_max_left _ _))
    · push Not at hab
      have hc1 := P22B.coeffE n d hm hab
      have hn0 : n ≠ 0 := by
        rintro rfl
        simp at hab
      have hne : (derivative n * d - n * derivative d).coeff (n.natDegree - 1 + d.natDegree) ≠ 0 := by
        rw [hc1]
        refine mul_ne_zero (leadingCoeff_ne_zero.2 hn0) ?_
        rw [sub_ne_zero]
        exact_mod_cast hab.ne'
      have hle := le_natDegree_of_ne_zero hne
      have hdeq := congrArg natDegree hEq
      rw [natDegree_mul hE hq0, natDegree_mul hN hd] at hdeq
      exact le_trans natDegree_mul_le (le_trans (by omega) (le_max_right _ _))
  · rw [hq]
    simp only [derivative_mul]
    linear_combination q * hEq
