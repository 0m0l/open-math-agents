import OMAStatements.S_mo_353923

open OMA.S_mo_353923

namespace OMA.P_mo_353923

lemma value_zero (p : ℕ) [Fact p.Prime] {R : Type*} [CommRing R]
    [Algebra (ZMod p) R] : artinHasseValue p (0 : R) = 1 := by
  have hp := (Fact.out : p.Prime).ne_zero
  have hc : (artinHasseLog p).constantCoeff = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, artinHasseLog,
      PowerSeries.coeff_mk]
    simp [pow_ne_zero _ hp]
  have h : PowerSeries.coeff 0 ((PowerSeries.exp ℚ).subst (artinHasseLog p)) = 1 := by
    rw [PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero' hc),
      finsum_eq_single _ 0]
    · simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_exp]
    · intro n hn
      simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow, hc, zero_pow hn]
  rw [artinHasseValue, finsum_eq_single _ 0]
  · simp [artinHasseCoeff, h]
  · intro n hn
    simp [zero_pow hn]

end OMA.P_mo_353923

theorem OMA.solution : type_of% @OMA.S_mo_353923.main := by
  classical
  intro p hp R _ _ x y _ _
  have h := WittVector.verschiebung_mul_frobenius y x
  rw [mul_comm y, mul_comm (WittVector.verschiebung y)] at h
  unfold cartierPairing
  rw [← h]
  let g : ℕ → R := fun n => artinHasseValue p ((WittVector.frobenius x * y).coeff n)
  change finprod g = _
  rw [← finprod_emb_domain' Nat.succ_injective g]
  apply finprod_congr
  intro n
  cases n with
  | zero =>
    have hn : 0 ∉ Set.range Nat.succ := by simp
    simp [hn, OMA.P_mo_353923.value_zero]
  | succ n =>
    have hn : n.succ ∈ Set.range Nat.succ := ⟨n, rfl⟩
    have he : Classical.choose hn = n := Nat.succ_injective (Classical.choose_spec hn)
    simp [hn, he, g]
