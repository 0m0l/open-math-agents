import OMAStatements.S_mo_424394
import Mathlib

open PowerSeries

namespace Cum424

abbrev P := MvPolynomial ℕ ℚ

noncomputable def D (k : ℕ) (g : PowerSeries P) : PowerSeries P :=
  PowerSeries.mk fun n => MvPolynomial.pderiv k (coeff n g)

theorem coeff_D (k n : ℕ) (g : PowerSeries P) :
    coeff n (D k g) = MvPolynomial.pderiv k (coeff n g) := by
  simp [D, coeff_mk]

theorem D_sub (k : ℕ) (g h : PowerSeries P) : D k (g - h) = D k g - D k h := by
  ext n; simp [coeff_D]

theorem D_one (k : ℕ) : D k (1 : PowerSeries P) = 0 := by
  ext n
  rw [coeff_D, coeff_one]
  split_ifs <;> simp

theorem D_mul (k : ℕ) (g h : PowerSeries P) : D k (g * h) = D k g * h + g * D k h := by
  refine PowerSeries.ext (fun n => ?_)
  rw [coeff_D, coeff_mul, map_add, coeff_mul, coeff_mul, map_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  rw [Derivation.leibniz, coeff_D, coeff_D, smul_eq_mul, smul_eq_mul]
  ring

theorem D_pow (k : ℕ) (g : PowerSeries P) (d : ℕ) :
    D k (g ^ (d + 1)) = ((d + 1 : ℕ) : PowerSeries P) * g ^ d * D k g := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ, D_mul, ih]
    push_cast
    ring

theorem pow_coeff_zero (g : PowerSeries P) (hg : constantCoeff g = 0) (d n : ℕ) (hn : n < d)
    (u : PowerSeries P) : coeff n (g ^ d * u) = 0 := by
  obtain ⟨v, hv⟩ := (PowerSeries.X_dvd_iff).2 hg
  rw [hv, mul_pow, mul_assoc, coeff_X_pow_mul']
  simp [show ¬ d ≤ n by omega]

end Cum424

open Cum424 OMA.S_mo_424394

theorem f_cc : constantCoeff OMA.S_mo_424394.f = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, OMA.S_mo_424394.f, coeff_mk]
  simp [mom]

theorem g_cc : constantCoeff (OMA.S_mo_424394.f - 1) = 0 := by
  rw [map_sub, f_cc, map_one, sub_self]

theorem Df_eq (k : ℕ) (hk : 1 ≤ k) :
    D k OMA.S_mo_424394.f = PowerSeries.C (MvPolynomial.C (1 / (k.factorial : ℚ))) * X ^ k := by
  ext n
  rw [coeff_D, OMA.S_mo_424394.f, coeff_mk, coeff_C_mul, coeff_X_pow]
  rw [Derivation.leibniz, MvPolynomial.pderiv_C, smul_zero, add_zero, smul_eq_mul]
  by_cases hn : n = 0
  · subst hn
    have hk0 : (0 : ℕ) ≠ k := by omega
    simp [mom, hk0]
  · simp only [mom, hn, if_false, MvPolynomial.pderiv_X]
    by_cases hnk : n = k
    · subst hnk; simp
    · simp [hnk, Pi.single_apply, Ne.symm hnk]

theorem inv_coeff (m N : ℕ) (hN : m < N) :
    coeff m (invOfUnit OMA.S_mo_424394.f 1) =
      ∑ e ∈ Finset.range N, (-1) ^ e * coeff m ((OMA.S_mo_424394.f - 1) ^ e) := by
  have hcc := f_cc
  have hgc := g_cc
  set f := OMA.S_mo_424394.f
  set g := f - 1 with hg
  have hinv : f * invOfUnit f 1 = 1 := mul_invOfUnit f 1 (by rw [Units.val_one]; exact hcc)
  have hgeom := geom_sum_mul_neg (-g) N
  have hf : (1 - -g) = f := by rw [hg]; ring
  rw [hf] at hgeom
  have key : invOfUnit f 1 = (∑ i ∈ Finset.range N, (-g) ^ i) + (-g) ^ N * invOfUnit f 1 := by
    calc invOfUnit f 1 = ((∑ i ∈ Finset.range N, (-g) ^ i) * f + (-g) ^ N) * invOfUnit f 1 := by
          rw [hgeom]; ring
      _ = _ := by rw [add_mul, mul_assoc (∑ i ∈ Finset.range N, (-g) ^ i), hinv, mul_one]
  rw [key, map_add, map_sum]
  have h0 : coeff m ((-g) ^ N * invOfUnit f 1) = 0 :=
    pow_coeff_zero (-g) (by rw [map_neg, hgc, neg_zero]) N m hN _
  rw [h0, add_zero]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  rw [neg_pow, show ((-1 : PowerSeries P) ^ e) = PowerSeries.C ((-1 : P) ^ e) by simp, coeff_C_mul]

theorem cum_eq (n : ℕ) :
    coeff n (logOf OMA.S_mo_424394.f) = ∑ d ∈ Finset.range (n + 1),
      coeff d (PowerSeries.log P) * coeff n ((OMA.S_mo_424394.f - 1) ^ d) := by
  rw [logOf_eq, coeff_subst' (HasSubst.of_constantCoeff_zero' g_cc)]
  rw [finsum_eq_sum_of_support_subset (s := Finset.range (n + 1))]
  · rfl
  · intro d hd
    simp only [Function.mem_support] at hd
    simp only [Finset.coe_range, Set.mem_Iio]
    by_contra hdn
    apply hd
    have := pow_coeff_zero _ g_cc d n (by omega) 1
    rw [mul_one] at this
    rw [this, smul_zero]

theorem OMA.solution : type_of% @OMA.S_mo_424394.main := by
  intro n k hk
  have hDg : D k (OMA.S_mo_424394.f - 1) =
      PowerSeries.C (MvPolynomial.C (1 / (k.factorial : ℚ))) * X ^ k := by
    rw [D_sub, D_one, sub_zero, Df_eq k hk]
  have hlogc : ∀ d, MvPolynomial.pderiv k (coeff d (PowerSeries.log P)) = 0 := by
    intro d; rw [coeff_log]; split_ifs <;> simp
  have hterm : ∀ e : ℕ, MvPolynomial.pderiv k (coeff (e + 1) (PowerSeries.log P) *
      coeff n ((OMA.S_mo_424394.f - 1) ^ (e + 1))) =
      (-1) ^ e * (MvPolynomial.C (1 / (k.factorial : ℚ)) *
        (if k ≤ n then coeff (n - k) ((OMA.S_mo_424394.f - 1) ^ e) else 0)) := by
    intro e
    rw [Derivation.leibniz, hlogc, smul_zero, add_zero, smul_eq_mul, ← coeff_D, D_pow, hDg]
    rw [show ((e + 1 : ℕ) : PowerSeries P) * (OMA.S_mo_424394.f - 1) ^ e *
        (PowerSeries.C (MvPolynomial.C (1 / (k.factorial : ℚ))) * X ^ k)
        = PowerSeries.C (((e + 1 : ℕ) : P) * MvPolynomial.C (1 / (k.factorial : ℚ))) *
          ((OMA.S_mo_424394.f - 1) ^ e * X ^ k) by simp; ring]
    rw [coeff_C_mul, coeff_mul_X_pow', coeff_log, if_neg (by omega)]
    have hc : algebraMap ℚ P ((-1 : ℚ) ^ (e + 1 + 1) / ((e + 1 : ℕ) : ℚ)) * ((e + 1 : ℕ) : P)
        = (-1) ^ e := by
      rw [← map_natCast (algebraMap ℚ P), ← map_mul]
      rw [show ((-1 : ℚ) ^ (e + 1 + 1) / ((e + 1 : ℕ) : ℚ)) * ((e + 1 : ℕ) : ℚ) = (-1) ^ e by
        field_simp; ring]
      simp
    calc _ = (algebraMap ℚ P ((-1 : ℚ) ^ (e + 1 + 1) / ((e + 1 : ℕ) : ℚ)) * ((e + 1 : ℕ) : P)) *
          (MvPolynomial.C (1 / (k.factorial : ℚ)) *
            (if k ≤ n then coeff (n - k) ((OMA.S_mo_424394.f - 1) ^ e) else 0)) := by
          push_cast; ring
      _ = _ := by rw [hc]
  have hcum : MvPolynomial.pderiv k (OMA.S_mo_424394.cum n) = (n.factorial : P) *
      ∑ e ∈ Finset.range n, (-1) ^ e * (MvPolynomial.C (1 / (k.factorial : ℚ)) *
        (if k ≤ n then coeff (n - k) ((OMA.S_mo_424394.f - 1) ^ e) else 0)) := by
    rw [OMA.S_mo_424394.cum, Derivation.leibniz, Derivation.map_natCast, smul_zero, add_zero,
      smul_eq_mul, cum_eq, map_sum, Finset.sum_range_succ']
    simp only [hterm]
    rw [show coeff 0 (PowerSeries.log P) = 0 by simp, zero_mul, map_zero, add_zero]
  rw [hcum, OMA.S_mo_424394.p]
  by_cases hkn : k ≤ n
  · rw [inv_coeff (n - k) n (by omega)]
    simp only [if_pos hkn]
    have hq : ((n.factorial : ℚ) * (1 / (k.factorial : ℚ))) =
        (n.choose k : ℚ) * ((n - k).factorial : ℚ) := by
      rw [← Nat.choose_mul_factorial_mul_factorial hkn]
      push_cast
      field_simp
    have hfac : (n.factorial : P) * MvPolynomial.C (1 / (k.factorial : ℚ)) =
        (n.choose k : P) * ((n - k).factorial : P) := by
      have := congrArg (MvPolynomial.C (σ := ℕ)) hq
      simpa [map_mul, map_natCast] using this
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    linear_combination ((-1) ^ e * coeff (n - k) ((OMA.S_mo_424394.f - 1) ^ e)) * hfac
  · simp [hkn, Nat.choose_eq_zero_of_lt (by omega : n < k)]
