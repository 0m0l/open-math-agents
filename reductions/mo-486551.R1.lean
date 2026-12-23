import OMAStatements.S_mo_486551

/-! Credit: @bigdegenenergy.
Split off rings of integers isomorphic to ℤ. This covers the standard
basis over ℚ and also every basis of every nonzero ideal over ℚ.
In this case a basis consists of one generator, and the admissible
coefficients are the two signed copies of the primes up to B.
-/

open NumberField Filter
open scoped Topology
open OMA.S_mo_486551 (goodTuples)

namespace OMA.R_mo_486551_R1

/-- Exact count in the rational integer case. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Nonempty (𝓞 K ≃+* ℤ) →
    ∀ (I : Ideal (𝓞 K)), I ≠ ⊥ →
      ∀ (d : ℕ) (b : Module.Basis (Fin d) ℤ I),
        d = 1 ∧ ∀ B : ℕ, goodTuples b B = 2 * Nat.primeCounting B

/-- The estimate for the complementary number fields. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], ¬ Nonempty (𝓞 K ≃+* ℤ) →
    ∀ (I : Ideal (𝓞 K)), I ≠ ⊥ →
      ∀ (d : ℕ) (b : Module.Basis (Fin d) ℤ I),
        ∃ (c C : ℝ) (B₀ : ℕ), 0 < c ∧ 0 < C ∧ 2 ≤ B₀ ∧
          ∀ B : ℕ, B₀ ≤ B →
            let ratio := (goodTuples b B : ℝ) / (2 * (B : ℝ)) ^ d
            c / Real.log (B : ℝ) ≤ ratio ∧ ratio ≤ C / Real.log (B : ℝ)

theorem prime_bounds :
    ∃ (c C : ℝ) (B₀ : ℕ), 0 < c ∧ 0 < C ∧ 2 ≤ B₀ ∧
      ∀ B : ℕ, B₀ ≤ B →
        c / Real.log (B : ℝ) ≤ (Nat.primeCounting B : ℝ) / B ∧
        (Nat.primeCounting B : ℝ) / B ≤ C / Real.log (B : ℝ) := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hshift : Tendsto (fun B : ℕ => (B : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun B => le_add_of_nonneg_right (by norm_num))
      tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun B : ℕ => Real.log ((B : ℝ) + 1) / (B : ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp hshift
  have hlower := hlim.eventually (eventually_lt_nhds (half_pos hlog))
  have hupper := tendsto_natCast_atTop_atTop.eventually
    (Chebyshev.eventually_primeCounting_le (ε := 1) zero_lt_one)
  obtain ⟨L, hL⟩ := eventually_atTop.mp hlower
  obtain ⟨U, hU⟩ := eventually_atTop.mp hupper
  refine ⟨Real.log 2 / 2, Real.log 4 + 1, max 2 (max L U), half_pos hlog, ?_,
    le_max_left _ _, ?_⟩
  · have := Real.log_pos (show (1 : ℝ) < 4 by norm_num)
    linarith
  intro B hB
  have h2 : 2 ≤ B := (le_max_left _ _).trans hB
  have hpos : 0 < (B : ℝ) := by exact_mod_cast (show 0 < B by omega)
  have hlogB : 0 < Real.log (B : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < B by omega))
  have he := (div_lt_iff₀ hpos).mp (hL B (by omega))
  have hlow := Chebyshev.pi_ge B
  have hup := hU B (by omega)
  simp only [Nat.floor_natCast] at hup
  constructor
  · apply (le_div_iff₀ hpos).mpr
    refine le_trans ?_ hlow
    apply (le_div_iff₀ hlogB).mpr
    rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hlogB.ne']
    nlinarith
  · apply (div_le_iff₀ hpos).mpr
    simpa only [div_mul_eq_mul_div] using hup

theorem main : H1 → H2 → type_of% @OMA.S_mo_486551.main := by
  classical
  intro h1 h2 K _ _ I hI d b
  by_cases h : Nonempty (𝓞 K ≃+* ℤ)
  · obtain ⟨hd, hc⟩ := h1 K h I hI d b
    obtain ⟨c, C, B₀, hcpos, hCpos, hB₀, hbounds⟩ := prime_bounds
    refine ⟨c, C, B₀, hcpos, hCpos, hB₀, ?_⟩
    intro B hB
    dsimp only
    simp only [hc B, Nat.cast_mul, Nat.cast_ofNat]
    subst d
    rw [pow_one, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
    exact hbounds B hB
  · exact h2 K h I hI d b

end OMA.R_mo_486551_R1
