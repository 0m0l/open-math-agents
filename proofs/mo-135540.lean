import OMAStatements.S_mo_135540

open IsDedekindDomain.HeightOneSpectrum
open WeierstrassCurve

namespace FifteenIsogeny
variable {p : ℕ} [Fact p.Prime]

private theorem small_of_positive (a : ℤ_[p]) (h : 0 < (a : ℚ_[p]).valuation) :
    (IsDiscreteValuationRing.maximalIdeal ℤ_[p]).valuation ℚ_[p]
      (algebraMap ℤ_[p] ℚ_[p] a) < 1 := by
  rw [valuation_lt_one_iff_mem]
  change a ∈ IsLocalRing.maximalIdeal ℤ_[p]
  rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton, ← PadicInt.norm_lt_one_iff_dvd]
  have ha : (a : ℚ_[p]) ≠ 0 := by
    intro hz
    rw [hz, Padic.valuation_zero] at h
    omega
  rw [PadicInt.norm_def, Padic.norm_eq_zpow_neg_valuation ha]
  exact (zpow_lt_one_iff_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)).mpr (neg_lt_zero.mpr h)

theorem additive (W : WeierstrassCurve ℚ_[p]) [W.IsElliptic] [W.IsMinimal ℤ_[p]]
    (positive : 0 < W.j.valuation) (nontriple : ¬ (3:ℤ) ∣ W.j.valuation) :
    W.HasAdditiveReduction ℤ_[p] := by
  have j_ne : W.j ≠ 0 := by
    intro hz
    rw [hz, Padic.valuation_zero] at positive
    omega
  have delta_ne : W.Δ ≠ 0 := W.isUnit_Δ.ne_zero
  have invariant : W.j * W.Δ = W.c₄^3 := by
    change (↑(W.Δ'⁻¹) * W.c₄^3) * ↑W.Δ' = _
    calc
      _ = (↑(W.Δ'⁻¹) * ↑W.Δ') * W.c₄^3 := by ring
      _ = _ := by simp [delta_ne]
  have relation := congrArg Padic.valuation invariant
  rw [Padic.valuation_mul j_ne delta_ne, Padic.valuation_pow] at relation
  have intD := integralModel_Δ_eq ℤ_[p] W
  have intC := integralModel_c₄_eq ℤ_[p] W
  have d_nonneg : 0 ≤ W.Δ.valuation := by
    rw [← intD]
    exact PadicInt.valuation_coe_nonneg
  have d_pos : 0 < W.Δ.valuation := by
    by_contra! hd
    apply nontriple
    exact ⟨W.c₄.valuation, by omega⟩
  have c_pos : 0 < W.c₄.valuation := by omega
  refine { badReduction := ?_, additiveReduction := ?_ }
  · rw [← intD] at d_pos ⊢
    exact small_of_positive _ d_pos
  · rw [← intC] at c_pos ⊢
    exact small_of_positive _ c_pos

end FifteenIsogeny

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private theorem fourValuations {j : ℚ} (h : j ∈ OMA.S_mo_135540.fourJ) :
    padicValRat 5 j = 1 ∨ padicValRat 5 j = 2 := by
  simp only [OMA.S_mo_135540.fourJ, Set.mem_insert_iff, Set.mem_singleton_iff] at h
  rcases h with rfl | rfl | rfl | rfl <;> decide +kernel

theorem OMA.solution : type_of% @OMA.S_mo_135540.main := by
  refine ⟨fun _ _ W _ _ => FifteenIsogeny.additive W, ?_⟩
  intro E _ hj
  let L := E.map (Rat.castHom ℚ_[5])
  have allModels (C : WeierstrassCurve.VariableChange ℚ_[5])
      (hmin : (C • L).IsMinimal ℤ_[5]) : (C • L).HasAdditiveReduction ℤ_[5] := by
    have val_eq : (C • L).j.valuation = padicValRat 5 E.j := by
      rw [WeierstrassCurve.variableChange_j]
      simp only [L, WeierstrassCurve.map_j]
      exact Padic.valuation_ratCast E.j
    have alternatives := fourValuations hj
    apply FifteenIsogeny.additive
    · rw [val_eq]; omega
    · rw [val_eq]; omega
  obtain ⟨C,hC⟩ := L.exists_isMinimal ℤ_[5]
  exact ⟨⟨C, allModels C hC⟩, allModels⟩
