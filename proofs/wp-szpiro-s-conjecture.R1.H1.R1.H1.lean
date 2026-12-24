import OMAReductions.R_wp_szpiro_s_conjecture_R1_H1_R1

-- Step wp-szpiro-s-conjecture.R1.H1.R1.H1: Multiplicative reduction implies coprime c₄ and Δ
-- Credit: @joshuadc11

/-!
Unconditional proof of `OMA.R_wp_szpiro_s_conjecture_R1_H1_R1.H1`:

If an integral Weierstrass curve `W : WeierstrassCurve ℤ` with `W.Δ ≠ 0` has multiplicative
reduction over `ℤ_[p]` at every prime `p ∣ |W.Δ|`, then `Nat.Coprime W.c₄.natAbs W.Δ.natAbs`.

Proof: For any prime `p` dividing both `W.c₄.natAbs` and `W.Δ.natAbs`, the multiplicative
reduction hypothesis at `p` asserts `valuation ℚ_[p] (maximalIdeal ℤ_[p]) (W.map ...).c₄ = 1`.
On the other hand, `(p : ℤ) ∣ W.c₄` implies `(W.c₄ : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p]`,
since `(p : ℤ_[p])` is a nonunit (`‖(p : ℤ_[p])‖ = (p : ℝ)⁻¹ ≠ 1`). By
`IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem`, this forces the valuation of
`(W.map ...).c₄` to be strictly less than `1`, a contradiction.
-/

namespace OMA.SemistableCoprime

theorem main : OMA.R_wp_szpiro_s_conjecture_R1_H1_R1.H1 := by
  intro W hΔ hsemi
  refine Nat.coprime_of_dvd' fun p hp hpc4 hpΔ => ?_
  have : Fact p.Prime := ⟨hp⟩
  have hp_mem : p ∈ W.Δ.natAbs.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, hpΔ, Int.natAbs_ne_zero.mpr hΔ⟩
  have hmul := @hsemi p ⟨hp⟩ hp_mem
  have hval1 :
      IsDedekindDomain.HeightOneSpectrum.valuation ℚ_[p]
        (IsDiscreteValuationRing.maximalIdeal ℤ_[p])
        (W.map (algebraMap ℤ ℚ_[p])).c₄ = 1 :=
    hmul.multiplicativeReduction
  have hc4_dvd : (p : ℤ) ∣ W.c₄ := Int.natCast_dvd.mpr hpc4
  obtain ⟨k, hk⟩ := hc4_dvd
  have hp_nonunit : ¬ IsUnit (p : ℤ_[p]) := by
    rw [PadicInt.isUnit_iff, PadicInt.norm_p]
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
    intro hinv
    have : (p : ℝ) = 1 := by
      have hmul1 : (p : ℝ) * (p : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hp0.ne'
      rw [hinv, mul_one] at hmul1
      exact hmul1
    linarith
  have hp_mem_max : (p : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p] :=
    (IsLocalRing.mem_maximalIdeal _).mpr hp_nonunit
  have hc4_mem_max : (W.c₄ : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
    have hcast : (W.c₄ : ℤ_[p]) = (p : ℤ_[p]) * (k : ℤ_[p]) := by
      rw [hk]
      push_cast
      rfl
    rw [hcast]
    exact Ideal.mul_mem_right (k : ℤ_[p]) _ hp_mem_max
  have hval_lt :
      IsDedekindDomain.HeightOneSpectrum.valuation ℚ_[p]
        (IsDiscreteValuationRing.maximalIdeal ℤ_[p])
        (algebraMap ℤ_[p] ℚ_[p] (W.c₄ : ℤ_[p])) < 1 :=
    (IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem
      (IsDiscreteValuationRing.maximalIdeal ℤ_[p]) (W.c₄ : ℤ_[p])).mpr hc4_mem_max
  have hc4_eq :
      algebraMap ℤ_[p] ℚ_[p] (W.c₄ : ℤ_[p]) = (W.map (algebraMap ℤ ℚ_[p])).c₄ := by
    rw [WeierstrassCurve.map_c₄, map_intCast, eq_intCast]
  rw [hc4_eq, hval1] at hval_lt
  exact absurd hval_lt (lt_irrefl 1)

end OMA.SemistableCoprime

theorem OMA.solution : OMA.R_wp_szpiro_s_conjecture_R1_H1_R1.H1 := OMA.SemistableCoprime.main
