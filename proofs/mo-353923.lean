import OMAStatements.S_mo_353923

-- Crux (the Witt vector projection formula).
-- For every p : ℕ with Fact p.Prime, every R : Type* with CommRing R,
-- and every x y : WittVector p R,
-- x * WittVector.verschiebung y =
--   WittVector.verschiebung (WittVector.frobenius x * y).

open OMA.S_mo_353923
open scoped BigOperators

private theorem artinHasseValue_zero (p : ℕ) [Fact p.Prime] {R : Type*}
    [CommRing R] [Algebra (ZMod p) R] : artinHasseValue p (0 : R) = 1 := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hlog : (artinHasseLog p).constantCoeff = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, artinHasseLog, PowerSeries.coeff_mk]
    exact Finset.sum_eq_zero fun r _ => if_neg (pow_ne_zero r hp.ne')
  have hexp : PowerSeries.coeff 0 ((PowerSeries.exp ℚ).subst (artinHasseLog p)) = 1 := by
    rw [PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero' hlog)]
    simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow, hlog]
    rw [finsum_eq_single _ 0]
    · simp
    · intro n hn
      rw [zero_pow hn, smul_zero]
  unfold artinHasseValue
  rw [finsum_eq_single _ 0]
  · simp [artinHasseCoeff, hexp]
  · intro n hn
    rw [zero_pow hn, mul_zero]

theorem OMA.solution : type_of% @OMA.S_mo_353923.main := by
  intro p _ R _ _ x y _ _
  unfold cartierPairing
  rw [mul_comm x (WittVector.verschiebung y), ← WittVector.verschiebung_mul_frobenius,
    mul_comm y (WittVector.frobenius x)]
  let z := WittVector.frobenius x * y
  let f : ℕ → R := fun j => artinHasseValue p ((WittVector.verschiebung z).coeff j)
  have hzero : f 0 = 1 := by
    change artinHasseValue p ((WittVector.verschiebung z).coeff 0) = 1
    rw [WittVector.verschiebung_coeff_zero, artinHasseValue_zero]
  calc
    (∏ᶠ j, artinHasseValue p (z.coeff j)) = ∏ᶠ j, f (Nat.succ j) :=
      finprod_congr fun j => congrArg (artinHasseValue p)
        (WittVector.verschiebung_coeff_succ z j).symm
    _ = ∏ᶠ j ∈ Set.range Nat.succ, f j := (finprod_mem_range Nat.succ_injective).symm
    _ = ∏ᶠ j, f j := by
      rw [finprod_mem_def]
      apply finprod_congr
      intro j
      cases j with
      | zero => exact Set.mulIndicator_apply_eq_self.mpr fun _ => hzero
      | succ j => exact Set.mulIndicator_of_mem (Set.mem_range_self j) f
