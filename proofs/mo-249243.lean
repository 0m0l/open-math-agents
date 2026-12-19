import OMAStatements.S_mo_249243
import Mathlib
open OMA.S_mo_249243 HahnSeries
private noncomputable def T (i : ℤ) : K := single i 1
private lemma upperB : attainable identityChart cubicMap ![1,0,1] 2 := by
  refine ⟨T 0,T 1,T (-2), ?_, ?_⟩
  · intro i; fin_cases i
    · change reducesTo (T 0 ^ 3) 1
      norm_num [reducesTo,T,single_pow,coeff_single]
    · change reducesTo (T 1 ^ 3) 0
      norm_num [reducesTo,T,single_pow,coeff_single,order_single]
    · change reducesTo (T 1 ^ 2 * T (-2)) 1
      norm_num [reducesTo,T,single_pow,single_mul_single,coeff_single,order_single]
  · norm_num [identityChart,T,order_single]
theorem OMA.solution : type_of% @OMA.S_mo_249243.main := by
  rintro ⟨k,h⟩
  have hk := (h identityChart (by simp)).2 upperB
  obtain ⟨a,b,c,r,bd⟩ := (h veroneseChart (by simp)).1
  have hb := r 1
  have hc := r 2
  change 0 ≤ (b^3).order ∧ (b^3).coeff 0 = 0 at hb
  change 0 ≤ (b^2*c).order ∧ (b^2*c).coeff 0 = 1 at hc
  have hn : b^2*c ≠ 0 := by intro hz; simp [hz] at hc
  have hbn : b ≠ 0 := by intro hh; simp [hh] at hn
  have hcn : c ≠ 0 := by intro hh; simp [hh] at hn
  have hbpos : 0 < (b^3).order := by
    by_contra! hh
    have he := le_antisymm hh hb.1
    have hne : (b^3).coeff (b^3).order ≠ 0 := by
      have hn' := pow_ne_zero 3 hbn
      unfold HahnSeries.order
      split <;> rename_i hx
      · contradiction
      · exact Set.IsWF.min_mem (s := Function.support (b^3).coeff) _ _
    rw [he,hb.2] at hne
    contradiction
  have hcneg : (b^2*c).order ≤ 0 := by
    by_contra! hh
    have hz := coeff_eq_zero_of_lt_order hh
    rw [hc.2] at hz
    exact one_ne_zero hz
  have hh := bd (c^2) (by simp [veroneseChart])
  rw [order_mul (pow_ne_zero _ hbn) hcn, order_pow] at hcneg
  rw [order_pow] at hh hbpos
  simp only [nsmul_eq_mul, Nat.cast_ofNat] at hcneg hh hbpos
  omega
