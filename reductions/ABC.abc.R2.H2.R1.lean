import OMAReductions.R_ABC_abc_R2

-- Credit: @Oceanswave

/-!
# Fourth-Power Radical Collapse & Reciprocal-Integer Exponent Reduction for Quartic `abc`

`ABC.abc.R2.H2` asks that for every `δ > 0`, there is a uniform height bound `M` on all
pairwise-coprime positive triples `(A, B, C)` with `A + B = C`, `A = u ^ 4`, `C = v ^ 4`,
`16 ∣ A * B * C`, and `ABC.radical (A * B * C) ^ (1 + δ) < C`.

Because `A = u ^ 4` and `C = v ^ 4` are coprime fourth powers with `B = v ^ 4 - u ^ 4`, the
fourth-power exponents collapse inside the radical and the three factors `u`, `v ^ 4 - u ^ 4`,
and `v` remain pairwise coprime:
* `H1`: **Fourth-Power Radical Collapse & Coprime Multiplicativity**: for all coprime positive
  `u < v`, `ABC.radical (u ^ 4 * (v ^ 4 - u ^ 4) * v ^ 4) = ABC.radical u * ABC.radical (v ^ 4 - u ^ 4) * ABC.radical v`.
* `H2`: **Two-Variable Quartic-Difference `abc` Bound with Reciprocal-Integer Exponents**:
  for every integer `k ≥ 1`, there exists `M : ℕ` bounding `v` whenever `0 < u < v`,
  `u.Coprime v`, and `(rad u * rad (v ^ 4 - u ^ 4) * rad v) ^ (1 + 1 / k) < v ^ 4`.
-/

namespace OMA.R_ABC_abc_R2_H2_R1

/-- Fourth-power radical collapse and coprime multiplicativity: for coprime positive integers
`u < v`, the radical of `u ^ 4 * (v ^ 4 - u ^ 4) * v ^ 4` equals the product of the radicals
of `u`, `v ^ 4 - u ^ 4`, and `v`. -/
def H1 : Prop :=
  ∀ u v : ℕ, 0 < u → u < v → u.Coprime v →
    ABC.radical (u ^ 4 * (v ^ 4 - u ^ 4) * v ^ 4) =
      ABC.radical u * ABC.radical (v ^ 4 - u ^ 4) * ABC.radical v

/-- Quartic-difference `abc` height bound for reciprocal-integer excess `1 / k` (`k ≥ 1`) in
terms of coprime positive pairs `u < v` and the collapsed radical product. -/
def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ M : ℕ, ∀ u v : ℕ, 0 < u → u < v → u.Coprime v →
    ((ABC.radical u * ABC.radical (v ^ 4 - u ^ 4) * ABC.radical v : ℕ) : ℝ) ^
      (1 + (1 : ℝ) / (k : ℝ)) < (v : ℝ) ^ 4 → v ≤ M

theorem main : H1 → H2 → OMA.R_ABC_abc_R2.H2 := by
  intro h1 h2 δ hδ
  obtain ⟨k, hklt⟩ := exists_nat_gt ((1 : ℝ) / δ)
  have hk_pos : (0 : ℝ) < (k : ℝ) := lt_trans (div_pos zero_lt_one hδ) hklt
  have hk1 : 1 ≤ k := Nat.cast_pos.mp hk_pos
  have hk_inv : (1 : ℝ) / (k : ℝ) < δ := by
    have hmul : (1 : ℝ) < (k : ℝ) * δ := (div_lt_iff₀ hδ).mp hklt
    exact (div_lt_iff₀ hk_pos).mpr (by linarith)
  obtain ⟨M, hM⟩ := h2 k hk1
  refine ⟨M ^ 4, fun A B C hA hB _ hpair hsum ⟨u, hu⟩ ⟨v, hv⟩ _ hrad => ?_⟩
  have hu_pos : 0 < u := by
    by_contra h0
    have hu0 : u = 0 := by omega
    rw [hu0] at hu
    omega
  have huv : u < v := by
    by_contra hge
    have hle : v ≤ u := by omega
    have hpow : v ^ 4 ≤ u ^ 4 := Nat.pow_le_pow_left hle 4
    omega
  have hB_eq : B = v ^ 4 - u ^ 4 := by omega
  have hAC_cop : A.Coprime C :=
    hpair (Set.mem_insert A _)
      (Set.mem_insert_of_mem A (Set.mem_insert_of_mem B (Set.mem_singleton C))) (by omega)
  have hcop : u.Coprime v := by
    rw [hu, hv] at hAC_cop
    exact (Nat.coprime_pow_right_iff (by decide : 0 < 4) u v).mp
      ((Nat.coprime_pow_left_iff (by decide : 0 < 4) u (v ^ 4)).mp hAC_cop)
  have hrad_eq :
      ABC.radical (A * B * C) =
      ABC.radical u * ABC.radical (v ^ 4 - u ^ 4) * ABC.radical v := by
    rw [hu, hv, hB_eq]
    exact h1 u v hu_pos huv hcop
  have hrad_ge1 : (1 : ℝ) ≤ (ABC.radical (A * B * C) : ℝ) := by
    have hnat : 1 ≤ ABC.radical (A * B * C) := by
      unfold ABC.radical
      exact Nat.one_le_iff_ne_zero.mpr
        (Finset.prod_ne_zero_iff.mpr fun p hp => (Nat.mem_primeFactors.mp hp).1.ne_zero)
    exact_mod_cast hnat
  have hlt :
      ((ABC.radical u * ABC.radical (v ^ 4 - u ^ 4) * ABC.radical v : ℕ) : ℝ) ^
        (1 + (1 : ℝ) / (k : ℝ)) < (v : ℝ) ^ 4 := by
    rw [← hrad_eq]
    have hle := Real.rpow_le_rpow_of_exponent_le hrad_ge1 (by linarith : 1 + (1 : ℝ) / k ≤ 1 + δ)
    have hC_cast : (C : ℝ) = (v : ℝ) ^ 4 := by rw [hv]; push_cast; rfl
    linarith
  have hvM : v ≤ M := hM u v hu_pos huv hcop hlt
  rw [hv]
  exact Nat.pow_le_pow_left hvM 4

end OMA.R_ABC_abc_R2_H2_R1
