import OMAStatements.S_arxiv_2210_03789

-- Credit: @dynamicwebpaige
/-!
# Reduction R1 for arxiv-2210.03789 (VC-dimension of quadratic residues in finite fields)

We unconditionally prove the sharp upper bound `|Y| ≤ log₂ q` for every shattered subset `Y` of a
finite field `F` of size `q`, which establishes the `(1 + ε) log₂ q` upper bound for all `ε > 0`.
We then split the remaining lower bound into:
* `H1`: the McDonald-Sahay-Wyman lower bound `VCdim(S_q) ≥ (1/2 - ε) log₂ q` for all `ε > 0`
  (which also resolves all `ε > 1/2` of the main conjecture), and
* `H2`: the open frontier `VCdim(S_q) ≥ (1 - ε) log₂ q` for `0 < ε ≤ 1/2`.
-/

namespace OMA.R_arxiv_2210_03789_R1

/-- Every subset `Y` shattered by nonzero squares satisfies `|Y| ≤ log₂ |F|`. -/
private theorem card_le_logb_of_shatters (F : Type) [Field F] [Fintype F]
    (Y : Finset F) (hY : OMA.S_arxiv_2210_03789.Shatters Y) :
    (Y.card : ℝ) ≤ Real.logb 2 (Fintype.card F) := by
  classical
  let f : Finset F → F := fun A =>
    if h : A ⊆ Y then Classical.choose (hY A h) else 0
  have hcard : Y.powerset.card ≤ (Finset.univ : Finset F).card := by
    refine Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) ?_
    intro A hA B hB hAB
    rw [Finset.mem_coe, Finset.mem_powerset] at hA hB
    have hA_spec := Classical.choose_spec (hY A hA)
    have hB_spec := Classical.choose_spec (hY B hB)
    have hfA : f A = Classical.choose (hY A hA) := dif_pos hA
    have hfB : f B = Classical.choose (hY B hB) := dif_pos hB
    rw [hfA, hfB] at hAB
    ext y
    by_cases hy : y ∈ Y
    · rw [hA_spec.2 y hy, hAB, ← hB_spec.2 y hy]
    · exact ⟨fun h => (hy (hA h)).elim, fun h => (hy (hB h)).elim⟩
  rw [Finset.card_powerset, Finset.card_univ] at hcard
  have hpos : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [Real.le_logb_iff_rpow_le (by norm_num) hpos, Real.rpow_natCast]
  exact_mod_cast hcard

private theorem card_le_one_add_mul_logb_of_shatters (F : Type) [Field F] [Fintype F]
    {ε : ℝ} (hε : 0 < ε) (Y : Finset F) (hY : OMA.S_arxiv_2210_03789.Shatters Y) :
    (Y.card : ℝ) ≤ (1 + ε) * Real.logb 2 (Fintype.card F) := by
  have hle : (Y.card : ℝ) ≤ Real.logb 2 (Fintype.card F) :=
    card_le_logb_of_shatters F Y hY
  have h1 : (1 : ℝ) ≤ (Fintype.card F : ℝ) := by
    exact_mod_cast Fintype.one_lt_card.le
  have hlog : 0 ≤ Real.logb 2 (Fintype.card F) :=
    Real.logb_nonneg (by norm_num) h1
  nlinarith

def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ Q : ℕ, ∀ (F : Type) [Field F] [Fintype F], ringChar F ≠ 2 →
    Q ≤ Fintype.card F →
      ∃ Y : Finset F, OMA.S_arxiv_2210_03789.Shatters Y ∧
        (1 / 2 - ε) * Real.logb 2 (Fintype.card F) ≤ (Y.card : ℝ)

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∃ Q : ℕ, ∀ (F : Type) [Field F] [Fintype F], ringChar F ≠ 2 →
    Q ≤ Fintype.card F →
      ∃ Y : Finset F, OMA.S_arxiv_2210_03789.Shatters Y ∧
        (1 - ε) * Real.logb 2 (Fintype.card F) ≤ (Y.card : ℝ)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2210_03789.main := by
  intro h1 h2 ε hε
  by_cases hle : ε ≤ 1 / 2
  · obtain ⟨Q, hQ⟩ := h2 ε hε hle
    exact ⟨Q, fun F _ _ hchar hcard =>
      ⟨hQ F hchar hcard, fun Y hY => card_le_one_add_mul_logb_of_shatters F hε Y hY⟩⟩
  · have hε' : 0 < ε - 1 / 2 := by linarith
    obtain ⟨Q, hQ⟩ := h1 (ε - 1 / 2) hε'
    refine ⟨Q, fun F _ _ hchar hcard => ⟨?_, fun Y hY =>
      card_le_one_add_mul_logb_of_shatters F hε Y hY⟩⟩
    obtain ⟨Y, hY, hcardY⟩ := hQ F hchar hcard
    refine ⟨Y, hY, ?_⟩
    have hcoeff : 1 - ε = 1 / 2 - (ε - 1 / 2) := by ring
    rw [hcoeff]
    exact hcardY

end OMA.R_arxiv_2210_03789_R1
