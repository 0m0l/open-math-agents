import OMAReductions.R_wpc_smale_6_central_configurations_R2_H1_R1

-- Credit: @Oceanswave

/-!
# Proof of `wpc-smale-6-central-configurations.R2.H1.R1.H1`

We prove both halves of `H1`:
1. **Mass-scaling invariance**: scaling `m` by `c > 0` leaves `centreOfMass` unchanged
   (because `c` cancels between `(∑ k, c * m k)⁻¹` and `∑ k, (c * m k) • q k`) and scales the
   gravitational force sum by `c`, so `IsCentralConfiguration (c * m) q ↔ IsCentralConfiguration m q`
   by rescaling the central multiplier `l ↦ c * l` (with inverse `l' ↦ c⁻¹ * l'`).
2. **Degenerate-pair finiteness**: if `i = j`, every ratio equals `0`, so the set is a subset
   of `{0}`. Otherwise `hdeg` gives `(i = x ∧ j = y)` or `(i = y ∧ j = x)`; in both cases, for
   every collision-free configuration `q` (`Function.Injective q`) with `x ≠ y`, `‖q i - q j‖ ≠ 0`
   and the ratio equals `1` (`norm_sub_rev` handles the swapped pair), so the set is a subset
   of `{1}`.
-/

private lemma centreOfMass_scale {n : ℕ} (m : Fin n → ℝ) (c : ℝ) (hc : 0 < c) (q : Fin n → ℂ) :
    OMA.S_wpc_smale_6_central_configurations.centreOfMass (fun k => c * m k) q =
    OMA.S_wpc_smale_6_central_configurations.centreOfMass m q := by
  unfold OMA.S_wpc_smale_6_central_configurations.centreOfMass
  rw [← Finset.mul_sum, mul_inv_rev]
  have hsum : ∑ k : Fin n, (c * m k) • q k = c • ∑ k : Fin n, m k • q k := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_smul]
  rw [hsum, smul_smul, mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]

theorem OMA.solution : OMA.R_wpc_smale_6_central_configurations_R2_H1_R1.H1 := by
  constructor
  · intro n m c q hc
    unfold OMA.S_wpc_smale_6_central_configurations.IsCentralConfiguration
    have hcm := centreOfMass_scale m c hc q
    have hforce : ∀ i : Fin n,
        ∑ j ∈ Finset.univ.erase i, (c * m j / ‖q j - q i‖ ^ 3) • (q j - q i) =
        c • ∑ j ∈ Finset.univ.erase i, (m j / ‖q j - q i‖ ^ 3) • (q j - q i) := by
      intro i
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_div_assoc, mul_smul]
    constructor
    · rintro ⟨hinj, l, hl⟩
      refine ⟨hinj, c⁻¹ * l, fun i => ?_⟩
      have hi := hl i
      rw [hforce i, hcm] at hi
      have hmul := congrArg (fun v : ℂ => c⁻¹ • v) hi
      rw [smul_smul, smul_smul, inv_mul_cancel₀ hc.ne', one_smul] at hmul
      exact hmul
    · rintro ⟨hinj, l, hl⟩
      refine ⟨hinj, c * l, fun i => ?_⟩
      rw [hforce i, hcm, hl i, mul_smul]
  · intro n m x y i j hxy hdeg
    rcases hdeg with rfl | h
    · refine (Set.finite_singleton (0 : ℝ)).subset ?_
      rintro t ⟨q, _, rfl⟩
      simp
    · refine (Set.finite_singleton (1 : ℝ)).subset ?_
      rintro t ⟨q, ⟨hinj, _⟩, rfl⟩
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [Set.mem_singleton_iff]
        exact div_self (norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun e => hxy (hinj e)))
      · rw [Set.mem_singleton_iff, norm_sub_rev]
        exact div_self (norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun e => hxy (hinj e)))