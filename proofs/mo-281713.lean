import OMAStatements.S_mo_281713
import Mathlib

namespace OMA.W246

open scoped MatrixOrder Matrix.Norms.L2Operator
open OMA.S_mo_281713

theorem spec {n : ℕ} (A : Mat n) (hA : 0 ≤ A) : ∀ x ∈ spectrum ℝ A, 0 ≤ x ∧ x ≤ ‖A‖ := by
  intro x hx
  refine ⟨spectrum_nonneg_of_nonneg hA hx, ?_⟩
  have h := (CStarAlgebra.norm_le_iff_le_algebraMap A (norm_nonneg A) hA).1 le_rfl
  rw [le_algebraMap_iff_spectrum_le] at h
  exact h x hx

theorem P_eq {n : ℕ} (A : Mat n) (hA : 0 ≤ A) (t : ℕ) :
    partialSum A t = cfc (fun x : ℝ => ∑ k ∈ Finset.range (t+1), x ^ k) A := by
  have e : (fun x : ℝ => ∑ k ∈ Finset.range (t+1), x ^ k) =
      ∑ k ∈ Finset.range (t+1), (fun x : ℝ => x ^ k) := by
    ext x; simp [Finset.sum_apply]
  have hsa : IsSelfAdjoint A := IsSelfAdjoint.of_nonneg hA
  rw [e, cfc_sum (fun k : ℕ => fun x : ℝ => x ^ k) A _ (fun i _ => by fun_prop)]
  unfold partialSum
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [cfc_pow_id A k]

theorem contInv {n : ℕ} (A : Mat n) (hA : 0 ≤ A) (h1 : ‖A‖ < 1) :
    ContinuousOn (fun x : ℝ => (1 - x)⁻¹) (spectrum ℝ A) := by
  refine ContinuousOn.inv₀ (continuousOn_const.sub continuousOn_id) fun x hx => ?_
  have := spec A hA x hx
  intro h; linarith [this.2]

theorem S_eq {n : ℕ} (A : Mat n) (hA : 0 ≤ A) (h1 : ‖A‖ < 1) :
    totalSum A = cfc (fun x : ℝ => (1 - x)⁻¹) A := by
  have hsa : IsSelfAdjoint A := IsSelfAdjoint.of_nonneg hA
  have hc := contInv A hA h1
  have hgeom : totalSum A * (1 - A) = 1 := geom_series_mul_neg A h1
  have hOne : (1 : Mat n) - A = cfc (fun x : ℝ => 1 - x) A := by
    rw [cfc_sub (fun _ : ℝ => (1:ℝ)) (fun x : ℝ => x) A, cfc_const_one ℝ A, cfc_id' ℝ A]
  have hr : (1 - A) * cfc (fun x : ℝ => (1 - x)⁻¹) A = 1 := by
    rw [hOne, ← cfc_mul (fun x : ℝ => 1 - x) (fun x : ℝ => (1 - x)⁻¹) A]
    rw [← cfc_const_one ℝ A]
    apply cfc_congr
    intro x hx
    have := spec A hA x hx
    have : (1 - x) ≠ 0 := by intro h; linarith [this.2]
    simp [this]
  calc totalSum A = totalSum A * ((1 - A) * cfc (fun x : ℝ => (1 - x)⁻¹) A) := by rw [hr, mul_one]
    _ = cfc (fun x : ℝ => (1 - x)⁻¹) A := by rw [← mul_assoc, hgeom, one_mul]

theorem smul_mono' {n : ℕ} {X Y : Mat n} {c : ℝ} (hc : 0 ≤ c) (h : X ≤ Y) : c • X ≤ c • Y :=
  smul_le_smul_of_nonneg_left h hc

theorem scal1 (x : ℝ) (t : ℕ) : (∑ k ∈ Finset.range (t+1), x ^ k) * (1 - x) = 1 - x ^ (t+1) := by
  have := geom_sum_mul x (t+1)
  linear_combination -this

theorem I1 {n : ℕ} (A : Mat n) (hA : 0 ≤ A) (h1 : ‖A‖ < 1) (t : ℕ) :
    partialSum A t ≤ totalSum A := by
  have hsa : IsSelfAdjoint A := IsSelfAdjoint.of_nonneg hA
  rw [P_eq A hA t, S_eq A hA h1]
  apply cfc_mono (hg := contInv A hA h1)
  intro x hx
  have hs := spec A hA x hx
  have hx1 : 0 < 1 - x := by linarith [hs.2]
  rw [← one_div, le_div_iff₀ hx1, scal1]
  have : 0 ≤ x ^ (t+1) := pow_nonneg hs.1 _
  linarith

theorem I2 {n : ℕ} (A : Mat n) (hA : 0 ≤ A) (h1 : ‖A‖ < 1) (t : ℕ) :
    (1 - ‖A‖ ^ (t+1)) • totalSum A ≤ partialSum A t := by
  have hsa : IsSelfAdjoint A := IsSelfAdjoint.of_nonneg hA
  have hc := contInv A hA h1
  rw [P_eq A hA t, S_eq A hA h1,
    ← cfc_const_mul (1 - ‖A‖ ^ (t+1)) (fun x : ℝ => (1 - x)⁻¹) A hc]
  apply cfc_mono (hf := continuousOn_const.mul hc)
  intro x hx
  have hs := spec A hA x hx
  have hx1 : 0 < 1 - x := by linarith [hs.2]
  show (1 - ‖A‖ ^ (t+1)) * (1 - x)⁻¹ ≤ _
  rw [← div_eq_mul_inv, div_le_iff₀ hx1, scal1]
  have : x ^ (t+1) ≤ ‖A‖ ^ (t+1) := pow_le_pow_left₀ hs.1 hs.2 _
  linarith

theorem I3 {n : ℕ} (A : Mat n) (hA : 0 ≤ A) (t : ℕ) : 1 ≤ partialSum A t := by
  have hsa : IsSelfAdjoint A := IsSelfAdjoint.of_nonneg hA
  rw [P_eq A hA t, ← cfc_const_one ℝ A]
  apply cfc_mono (hf := continuousOn_const) (hg := by fun_prop)
  intro x hx
  have hs := (spectrum_nonneg_of_nonneg hA hx)
  rw [Finset.sum_range_succ']
  have : 0 ≤ ∑ k ∈ Finset.range t, x ^ (k+1) :=
    Finset.sum_nonneg fun k _ => pow_nonneg hs _
  simp only [pow_zero]
  linarith

theorem G {n : ℕ} (X Y : Mat n) (hX : 0 ≤ X) (hY : 1 ≤ Y) :
    IsLeast (scales X Y) (gamma X Y) := by
  have hY0 : 0 ≤ Y := le_trans zero_le_one hY
  have hne : (scales X Y).Nonempty := by
    refine ⟨max 1 ‖X‖, le_max_left _ _, ?_⟩
    have h1 : X ≤ ‖X‖ • (1 : Mat n) := by
      have := IsSelfAdjoint.le_algebraMap_norm_self (IsSelfAdjoint.of_nonneg hX)
      rwa [Algebra.algebraMap_eq_smul_one] at this
    have h2 : ‖X‖ • (1 : Mat n) ≤ ‖X‖ • Y := smul_mono' (norm_nonneg _) hY
    have h3 : ‖X‖ • Y ≤ max 1 ‖X‖ • Y := by
      have := smul_mono' (sub_nonneg.2 (le_max_right 1 ‖X‖)) hY0
      rw [smul_zero, sub_smul, sub_nonneg] at this
      exact this
    exact h1.trans (h2.trans h3)
  have hcl : IsClosed (scales X Y) := by
    have : scales X Y = Set.Ici 1 ∩ (fun c : ℝ => c • Y - X) ⁻¹' {a : Mat n | 0 ≤ a} := by
      ext c; simp [scales, sub_nonneg]
    rw [this]
    exact isClosed_Ici.inter (CStarAlgebra.isClosed_nonneg.preimage (by fun_prop))
  have hbdd : BddBelow (scales X Y) := ⟨1, fun c hc => hc.1⟩
  exact ⟨hcl.csInf_mem hne hbdd, fun c hc => csInf_le hbdd hc⟩

end OMA.W246

open OMA.S_mo_281713 in
open scoped MatrixOrder Matrix.Norms.L2Operator in
theorem OMA.solution : type_of% @OMA.S_mo_281713.main := by
  intro n A B ε hA hB hAn hBn _ _ _ _ t
  dsimp only
  have hPA0 : 0 ≤ partialSum A t := le_trans zero_le_one (OMA.W246.I3 A hA t)
  have hPB1 := OMA.W246.I3 B hB t
  have hSA0 : 0 ≤ totalSum A := hPA0.trans (OMA.W246.I1 A hA hAn t)
  have hSB1 : 1 ≤ totalSum B := hPB1.trans (OMA.W246.I1 B hB hBn t)
  have hL1 := OMA.W246.G _ _ hPA0 hPB1
  have hL2 := OMA.W246.G _ _ hSA0 hSB1
  refine ⟨hL1, hL2, ?_, ?_⟩
  · set g := gamma (partialSum A t) (partialSum B t)
    set gT := gamma (totalSum A) (totalSum B)
    have hα : 0 < 1 - ‖A‖ ^ (t+1) := by
      have := pow_lt_one₀ (norm_nonneg A) hAn (Nat.add_one_ne_zero t); linarith
    have hα1 : 1 - ‖A‖ ^ (t+1) ≤ 1 := by
      have := pow_nonneg (norm_nonneg A) (t+1); linarith
    obtain ⟨hg1, hg2⟩ := hL1.1
    have key : totalSum A ≤ (g / (1 - ‖A‖ ^ (t+1))) • totalSum B := by
      calc totalSum A = (1 - ‖A‖ ^ (t+1))⁻¹ • ((1 - ‖A‖ ^ (t+1)) • totalSum A) := by
            rw [smul_smul, inv_mul_cancel₀ hα.ne', one_smul]
        _ ≤ (1 - ‖A‖ ^ (t+1))⁻¹ • partialSum A t :=
            OMA.W246.smul_mono' (inv_nonneg.2 hα.le) (OMA.W246.I2 A hA hAn t)
        _ ≤ (1 - ‖A‖ ^ (t+1))⁻¹ • (g • partialSum B t) :=
            OMA.W246.smul_mono' (inv_nonneg.2 hα.le) hg2
        _ ≤ (1 - ‖A‖ ^ (t+1))⁻¹ • (g • totalSum B) :=
            OMA.W246.smul_mono' (inv_nonneg.2 hα.le)
              (OMA.W246.smul_mono' (by linarith) (OMA.W246.I1 B hB hBn t))
        _ = (g / (1 - ‖A‖ ^ (t+1))) • totalSum B := by
            rw [smul_smul, div_eq_inv_mul]
    have h1 : 1 ≤ g / (1 - ‖A‖ ^ (t+1)) := by rw [le_div_iff₀ hα]; linarith
    have := hL2.2 ⟨h1, key⟩
    rw [le_div_iff₀ hα] at this
    linarith
  · set g := gamma (partialSum A t) (partialSum B t)
    set gT := gamma (totalSum A) (totalSum B)
    have hβ : 0 < 1 - ‖B‖ ^ (t+1) := by
      have := pow_lt_one₀ (norm_nonneg B) hBn (Nat.add_one_ne_zero t); linarith
    have hβ1 : 1 - ‖B‖ ^ (t+1) ≤ 1 := by
      have := pow_nonneg (norm_nonneg B) (t+1); linarith
    obtain ⟨hg1, hg2⟩ := hL2.1
    have hSB : totalSum B ≤ (1 - ‖B‖ ^ (t+1))⁻¹ • partialSum B t := by
      calc totalSum B = (1 - ‖B‖ ^ (t+1))⁻¹ • ((1 - ‖B‖ ^ (t+1)) • totalSum B) := by
            rw [smul_smul, inv_mul_cancel₀ hβ.ne', one_smul]
        _ ≤ (1 - ‖B‖ ^ (t+1))⁻¹ • partialSum B t :=
            OMA.W246.smul_mono' (inv_nonneg.2 hβ.le) (OMA.W246.I2 B hB hBn t)
    have key : partialSum A t ≤ (gT / (1 - ‖B‖ ^ (t+1))) • partialSum B t := by
      calc partialSum A t ≤ totalSum A := OMA.W246.I1 A hA hAn t
        _ ≤ gT • totalSum B := hg2
        _ ≤ gT • ((1 - ‖B‖ ^ (t+1))⁻¹ • partialSum B t) :=
            OMA.W246.smul_mono' (by linarith) hSB
        _ = (gT / (1 - ‖B‖ ^ (t+1))) • partialSum B t := by
            rw [smul_smul, div_eq_mul_inv]
    have h1 : 1 ≤ gT / (1 - ‖B‖ ^ (t+1)) := by rw [le_div_iff₀ hβ]; linarith
    exact hL1.2 ⟨h1, key⟩
