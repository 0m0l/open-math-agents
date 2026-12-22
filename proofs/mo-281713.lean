import OMAStatements.S_mo_281713
open OMA.S_mo_281713
open scoped MatrixOrder Matrix.Norms.L2Operator
namespace OMAAux_S_mo_281713
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder

lemma facts {n : ℕ} (A : Mat n) (hA : 0 ≤ A) (h : ‖A‖ < 1) (t : ℕ) :
    1 ≤ partialSum A t ∧ partialSum A t ≤ totalSum A ∧
    (1 - ‖A‖ ^ (t+1)) • totalSum A ≤ partialSum A t ∧ IsSelfAdjoint (partialSum A t) := by
  have hsum : Summable (fun k : ℕ => A ^ k) := summable_geometric_of_norm_lt_one h
  have hpow : ∀ k : ℕ, 0 ≤ A ^ k := fun k => by
    rw [Matrix.nonneg_iff_posSemidef] at hA ⊢
    exact hA.pow k
  have htail : totalSum A = partialSum A t + A ^ (t+1) * totalSum A := by
    have e1 : ∑' k : ℕ, A ^ (k + (t+1)) = A ^ (t+1) * ∑' k : ℕ, A ^ k := by
      rw [← hsum.tsum_mul_left]
      exact tsum_congr fun k => by rw [← pow_add, add_comm]
    unfold totalSum partialSum
    rw [← e1]
    exact (hsum.sum_add_tsum_nat_add (t+1)).symm
  have hT0 : 0 ≤ totalSum A := tsum_nonneg hpow
  have h1 : 1 ≤ partialSum A t := by
    unfold partialSum
    have := Finset.single_le_sum (f := fun k => A ^ k) (fun k _ => hpow k)
      (Finset.mem_range.2 (Nat.succ_pos t))
    simpa using this
  have hsa : IsSelfAdjoint (partialSum A t) := by
    exact IsSelfAdjoint.of_nonneg (zero_le_one.trans h1)
  have h2 : partialSum A t ≤ totalSum A := by
    unfold totalSum partialSum
    exact hsum.sum_le_tsum _ (fun k _ => hpow k)
  have hle : ∀ k : ℕ, A ^ (t+1) * A ^ k ≤ ‖A‖ ^ (t+1) • A ^ k := by
    intro k
    have hAsa : IsSelfAdjoint A := IsSelfAdjoint.of_nonneg hA
    have e1 : A ^ (t+1) * A ^ k = cfc (fun x : ℝ => x ^ (t+1) * x ^ k) A := by
      rw [cfc_mul (fun x : ℝ => x ^ (t+1)) (fun x : ℝ => x ^ k) A, cfc_pow_id A (t+1), cfc_pow_id A k]
    have e2 : ‖A‖ ^ (t+1) • A ^ k = cfc (fun x : ℝ => ‖A‖ ^ (t+1) * x ^ k) A := by
      rw [cfc_const_mul (‖A‖ ^ (t+1)) (fun x : ℝ => x ^ k) A, cfc_pow_id A k]
    rw [e1, e2]
    refine cfc_mono fun x hx => ?_
    have hx0 : 0 ≤ x := spectrum_nonneg_of_nonneg hA hx
    have hx1 : x ≤ ‖A‖ := by
      have := spectrum.norm_le_norm_mul_of_mem hx
      rw [Real.norm_eq_abs, abs_of_nonneg hx0] at this
      refine this.trans ?_
      rcases subsingleton_or_nontrivial (Mat n) with hs | hs
      · exact absurd hx (by
          rw [spectrum.of_subsingleton]
          exact Set.notMem_empty x)
      · rw [norm_one, mul_one]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx0 hx1 _) (pow_nonneg hx0 _)
  have h3 : A ^ (t+1) * totalSum A ≤ ‖A‖ ^ (t+1) • totalSum A := by
    unfold totalSum
    rw [← hsum.tsum_mul_left, ← hsum.tsum_const_smul]
    exact Summable.tsum_le_tsum hle (hsum.mul_left _) (hsum.const_smul _)
  refine ⟨h1, h2, ?_, hsa⟩
  rw [sub_smul, one_smul, sub_le_iff_le_add]
  calc totalSum A = partialSum A t + A ^ (t+1) * totalSum A := htail
    _ ≤ partialSum A t + ‖A‖ ^ (t+1) • totalSum A := add_le_add le_rfl h3

lemma least {n : ℕ} (X Y : Mat n) (hX : IsSelfAdjoint X) (hY : 1 ≤ Y) :
    IsLeast (scales X Y) (gamma X Y) := by
  have hne : (scales X Y).Nonempty := by
    refine ⟨max 1 ‖X‖, le_max_left _ _, ?_⟩
    have h1 : X ≤ algebraMap ℝ (Mat n) ‖X‖ := IsSelfAdjoint.le_algebraMap_norm_self hX
    rw [Algebra.algebraMap_eq_smul_one] at h1
    have h0 : (0 : Mat n) ≤ 1 := zero_le_one
    calc X ≤ ‖X‖ • (1 : Mat n) := h1
      _ ≤ max 1 ‖X‖ • (1 : Mat n) := smul_le_smul_of_nonneg_right (le_max_right _ _) h0
      _ ≤ max 1 ‖X‖ • Y := smul_le_smul_of_nonneg_left hY (le_trans zero_le_one (le_max_left _ _))
  have hbd : BddBelow (scales X Y) := ⟨1, fun c hc => hc.1⟩
  have hcl : IsClosed (scales X Y) := by
    refine IsClosed.inter isClosed_Ici ?_
    have hc : Continuous fun c : ℝ => c • Y - X := (continuous_id.smul continuous_const).sub continuous_const
    have e : {c : ℝ | X ≤ c • Y} = (fun c : ℝ => c • Y - X) ⁻¹' {M | 0 ≤ M} := by
      ext c
      simp [sub_nonneg]
    change IsClosed {c : ℝ | X ≤ c • Y}
    rw [e]
    exact (CStarAlgebra.isClosed_nonneg).preimage hc
  exact ⟨hcl.csInf_mem hne hbd, fun c hc => csInf_le hbd hc⟩
theorem main_aux : ∀ (n : ℕ) (A B : Mat n) (ε : ℝ), 0 ≤ A → 0 ≤ B →
    ‖A‖ < 1 → ‖B‖ < 1 → 0 ≤ ε → ε < 1 →
    (1 - ε) • (1 - B) ≤ 1 - A → 1 - A ≤ (1 + ε) • (1 - B) →
    ∀ t : ℕ,
      let g := gamma (partialSum A t) (partialSum B t)
      let gTop := gamma (totalSum A) (totalSum B)
      IsLeast (scales (partialSum A t) (partialSum B t)) g ∧
      IsLeast (scales (totalSum A) (totalSum B)) gTop ∧
      (1 - ‖A‖ ^ (t + 1)) * gTop ≤ g ∧ g ≤ gTop / (1 - ‖B‖ ^ (t + 1))  := by
  intro n A B ε hA hB hAn hBn _ _ _ _ t g gTop
  have fA := facts A hA hAn t
  have fB := facts B hB hBn t
  have hTB : 1 ≤ totalSum B := fB.1.trans fB.2.1
  have hTAsa : IsSelfAdjoint (totalSum A) :=
    IsSelfAdjoint.of_nonneg ((zero_le_one.trans fA.1).trans fA.2.1)
  have L1 := least (partialSum A t) (partialSum B t) fA.2.2.2 fB.1
  have L2 := least (totalSum A) (totalSum B) hTAsa hTB
  refine ⟨L1, L2, ?_⟩
  have g1 : 1 ≤ g := L1.1.1
  have T1 : 1 ≤ gTop := L2.1.1
  have hg : partialSum A t ≤ g • partialSum B t := L1.1.2
  have hT : totalSum A ≤ gTop • totalSum B := L2.1.2
  have ha : 0 < 1 - ‖A‖ ^ (t+1) := by
    have := pow_lt_one₀ (norm_nonneg A) hAn (show t+1 ≠ 0 by omega)
    linarith
  have hb : 0 < 1 - ‖B‖ ^ (t+1) := by
    have := pow_lt_one₀ (norm_nonneg B) hBn (show t+1 ≠ 0 by omega)
    linarith
  have ha1 : 1 - ‖A‖ ^ (t+1) ≤ 1 := by
    have := pow_nonneg (norm_nonneg A) (t+1)
    linarith
  have hb1 : 1 - ‖B‖ ^ (t+1) ≤ 1 := by
    have := pow_nonneg (norm_nonneg B) (t+1)
    linarith
  constructor
  · have key : totalSum A ≤ (g / (1 - ‖A‖ ^ (t+1))) • totalSum B := by
      have h1 := (fA.2.2.1.trans hg).trans (smul_le_smul_of_nonneg_left fB.2.1 (le_trans zero_le_one g1))
      have h2 := smul_le_smul_of_nonneg_left h1 (inv_nonneg.2 ha.le)
      rw [inv_smul_smul₀ ha.ne', smul_smul] at h2
      rwa [div_eq_inv_mul]
    have hmem : g / (1 - ‖A‖ ^ (t+1)) ∈ scales (totalSum A) (totalSum B) := by
      refine ⟨?_, key⟩
      rw [le_div_iff₀ ha, one_mul]
      exact ha1.trans g1
    have := L2.2 hmem
    rw [le_div_iff₀ ha] at this
    rw [mul_comm]
    exact this
  · have key : partialSum A t ≤ (gTop / (1 - ‖B‖ ^ (t+1))) • partialSum B t := by
      have h1 := smul_le_smul_of_nonneg_left fB.2.2.1
        (div_nonneg (le_trans zero_le_one T1) hb.le)
      rw [smul_smul, div_mul_cancel₀ _ hb.ne'] at h1
      exact (fA.2.1.trans hT).trans h1
    refine L1.2 ⟨?_, key⟩
    rw [le_div_iff₀ hb, one_mul]
    exact hb1.trans T1
end OMAAux_S_mo_281713

theorem OMA.solution : type_of% @OMA.S_mo_281713.main := by exact @OMAAux_S_mo_281713.main_aux
