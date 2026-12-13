import OMAStatements.S_mo_193757

open scoped LaurentSeries WithZero
open Filter

namespace OMA

variable {k : Type*} [Field k]

/-- A power series with constant coefficient one has an `n`-th root whenever `n` is
invertible in the coefficient field.
adapted from `Polynomial.exists_powerSeries_root_of_simple_root` in
proofs/Erdos707.erdos_707.variants.small_sidon_sets.R1.H2.lean. -/
private theorem principalUnit_has_root (f : PowerSeries k)
    (hf : PowerSeries.constantCoeff f = 1) (n : ℕ) (hn : (n : k) ≠ 0) :
    ∃ g : PowerSeries k, g ^ n = f := by
  let P : Polynomial (PowerSeries k) := Polynomial.X ^ n - Polynomial.C f
  have hmonic : P.Monic := Polynomial.monic_X_pow_sub_C f (by
    rintro rfl
    exact hn (Nat.cast_zero))
  have hroot : P.eval 1 ∈ Ideal.span {(PowerSeries.X : PowerSeries k)} := by
    rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]
    simp [P, hf]
  have hsimple : IsUnit (Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries k)})
      (P.derivative.eval 1)) := by
    apply IsUnit.map (Ideal.Quotient.mk _)
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simpa [P, Polynomial.derivative_X_pow] using hn.isUnit
  obtain ⟨g, hg, _⟩ :=
    HenselianRing.is_henselian (I := Ideal.span {(PowerSeries.X : PowerSeries k)})
      P hmonic 1 hroot hsimple
  exact ⟨g, by simpa [P, Polynomial.IsRoot.def, sub_eq_zero] using hg⟩

/-- The image of a principal unit has valuation one, since its valuation has roots
of arbitrarily large degrees. -/
private theorem valuation_principalUnit (p : ℕ) [Fact p.Prime] [CharP k p]
    (σ : LaurentSeries k ≃ₐ[k] LaurentSeries k)
    (f : PowerSeries k) (hf : PowerSeries.constantCoeff f = 1) :
    Valued.v (σ (f : LaurentSeries k)) = (1 : ℤᵐ⁰) := by
  let v : Valuation (LaurentSeries k) ℤᵐ⁰ := Valued.v
  let z := σ (f : LaurentSeries k)
  change v z = 1
  have hz : z ≠ 0 := by
    intro h
    have hf₀ : f = 0 := by
      apply (IsFractionRing.injective (PowerSeries k) (LaurentSeries k))
      rw [map_zero]
      exact σ.injective (h.trans σ.map_zero.symm)
    rw [hf₀, map_zero] at hf
    exact zero_ne_one hf
  have hvz : v z ≠ 0 := v.ne_zero_iff.mpr hz
  let m := WithZero.log (v z)
  let n := p * m.natAbs + 1
  have hn : (n : k) ≠ 0 := by
    simp [n]
  obtain ⟨g, hg⟩ := principalUnit_has_root f hf n hn
  have hpow : z = (σ (g : LaurentSeries k)) ^ n := by
    rw [← map_pow, ← PowerSeries.coe_pow, hg]
  have hm : m = (n : ℤ) * WithZero.log (v (σ (g : LaurentSeries k))) := by
    dsimp only [m]
    rw [hpow, map_pow, WithZero.log_pow, nsmul_eq_mul]
  have hm₀ : m = 0 := by
    by_contra hm₀
    have hdvd : n ∣ m.natAbs := by
      refine ⟨(WithZero.log (v (σ (g : LaurentSeries k)))).natAbs, ?_⟩
      conv_lhs => rw [hm, Int.natAbs_mul, Int.natAbs_natCast]
    have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hm₀) hdvd
    have hp : 0 < p := (Fact.out : p.Prime).pos
    have hlt : m.natAbs < n := by
      dsimp only [n]
      exact Nat.lt_succ_of_le (Nat.le_mul_of_pos_left _ hp)
    exact (not_lt_of_ge hle) hlt
  rw [← WithZero.exp_log hvz, show WithZero.log (v z) = 0 from hm₀, WithZero.exp_zero]

/-- Each power series is the sum of a principal unit and a constant. -/
private theorem valuation_le_one_map (p : ℕ) [Fact p.Prime] [CharP k p]
    (σ : LaurentSeries k ≃ₐ[k] LaurentSeries k) (x : LaurentSeries k)
    (hx : Valued.v x ≤ (1 : ℤᵐ⁰)) : Valued.v (σ x) ≤ (1 : ℤᵐ⁰) := by
  obtain ⟨f, rfl⟩ := (LaurentSeries.val_le_one_iff_eq_coe k x).mp hx
  let c := PowerSeries.constantCoeff f - 1
  let u := f - PowerSeries.C c
  have hu : PowerSeries.constantCoeff u = 1 := by
    simp [u, c]
  have hf : f = u + PowerSeries.C c := (sub_add_cancel f _).symm
  have hc : ((PowerSeries.C c : PowerSeries k) : LaurentSeries k) =
      algebraMap k (LaurentSeries k) c := by
    rw [PowerSeries.coe_C, LaurentSeries.algebraMap_apply]
  conv_lhs => rw [hf]
  rw [PowerSeries.coe_add, map_add, hc, σ.commutes, ← hc]
  exact (Valued.v.map_add _ _).trans (max_le
    (valuation_principalUnit p σ u hu).le
    ((LaurentSeries.val_le_one_iff_eq_coe k _).mpr ⟨_, rfl⟩))

/-- An automorphism preserving the valuation ring preserves the ordering of valuations,
so inverse images of valuation balls are valuation balls.
adapted from `exists_adicCompletion_embedding` in
proofs/WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H1.lean. -/
private theorem continuous_of_valuation_le_one (σ : LaurentSeries k ≃ₐ[k] LaurentSeries k)
    (h : ∀ x : LaurentSeries k, Valued.v x ≤ (1 : ℤᵐ⁰) ↔ Valued.v (σ x) ≤ (1 : ℤᵐ⁰)) :
    Continuous σ := by
  let v : Valuation (LaurentSeries k) ℤᵐ⁰ := Valued.v
  have he : v.IsEquiv (v.comap σ.toRingHom) := Valuation.isEquiv_of_val_le_one h
  let f := σ.toRingHom.toAddMonoidHom
  change Continuous f
  refine continuous_of_continuousAt_zero f ?_
  rw [ContinuousAt, f.map_zero]
  have basis := Valued.hasBasis_nhds_zero (LaurentSeries k) ℤᵐ⁰
  refine (basis.tendsto_iff basis).mpr ?_
  intro γ _
  have hsurj : Function.Surjective v.restrict :=
    MonoidWithZeroHom.ValueGroup₀.restrict₀_surjective _
  obtain ⟨y, hy⟩ := hsurj γ.val
  have hy₀ : y ≠ 0 := by
    rintro rfl
    exact γ.ne_zero (hy.symm.trans (map_zero v.restrict))
  have hne : v.restrict (σ.symm y) ≠ 0 := by
    simpa only [map_ne_zero] using hy₀
  refine ⟨Units.mk0 _ hne, trivial, ?_⟩
  intro x hx
  change v.restrict x < v.restrict (σ.symm y) at hx
  change v.restrict (σ x) < γ.val
  rw [← hy, Valuation.restrict_lt_iff]
  rw [Valuation.restrict_lt_iff] at hx
  have hxy : v (σ x) < v (σ (σ.symm y)) := he.lt_iff_lt.mp hx
  simpa only [AlgEquiv.apply_symm_apply] using hxy

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_193757.main := by
  intro p _ k _ _ _ σ
  refine continuous_of_valuation_le_one σ fun x => ⟨valuation_le_one_map p σ x, ?_⟩
  intro hx
  simpa only [AlgEquiv.symm_apply_apply] using valuation_le_one_map p σ.symm (σ x) hx
