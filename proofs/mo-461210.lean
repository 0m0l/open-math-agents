-- Credit: @dynamicwebpaige
import OMAStatements.S_mo_461210
import Mathlib.Analysis.CStarAlgebra.GelfandDuality
import Mathlib.Analysis.Normed.Group.SeparationQuotient
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Order.Zorn
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.UrysohnsLemma

universe u

namespace MO461210Proof

open MeasureTheory OMA.S_mo_461210
open scoped BoundedContinuousFunction ENNReal ZeroAtInfty TensorProduct

section ProjectiveTensor

variable {A X Y F : Type u}
  [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

lemma projCrossNorm_set_nonempty (t : TensorProduct ℂ X F) :
    {r : ℝ | ∃ (n : ℕ) (x : Fin n → X) (z : Fin n → F),
      t = ∑ i, TensorProduct.tmul ℂ (x i) (z i) ∧ r = ∑ i, ‖x i‖ * ‖z i‖}.Nonempty := by
  induction t using TensorProduct.induction_on with
  | zero =>
    exact ⟨0, 0, Fin.elim0, Fin.elim0, by simp, by simp⟩
  | tmul x z =>
    exact ⟨‖x‖ * ‖z‖, 1, fun _ => x, fun _ => z, by simp, by simp⟩
  | add t₁ t₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨r₁, n₁, x₁, z₁, ht₁, hr₁⟩
    rcases ih₂ with ⟨r₂, n₂, x₂, z₂, ht₂, hr₂⟩
    refine ⟨r₁ + r₂, n₁ + n₂, Fin.append x₁ x₂, Fin.append z₁ z₂, ?_, ?_⟩
    · rw [Fin.sum_univ_add]
      simp [Fin.append_left, Fin.append_right, ht₁, ht₂]
    · rw [Fin.sum_univ_add]
      simp [Fin.append_left, Fin.append_right, hr₁, hr₂]

lemma projCrossNorm_bddBelow (t : TensorProduct ℂ X F) :
    BddBelow {r : ℝ | ∃ (n : ℕ) (x : Fin n → X) (z : Fin n → F),
      t = ∑ i, TensorProduct.tmul ℂ (x i) (z i) ∧ r = ∑ i, ‖x i‖ * ‖z i‖} := by
  refine ⟨0, ?_⟩
  rintro r ⟨n, x, z, _, rfl⟩
  exact Finset.sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)

lemma projCrossNorm_nonneg (t : TensorProduct ℂ X F) : 0 ≤ projCrossNorm X F t := by
  unfold projCrossNorm
  refine Real.sInf_nonneg ?_
  rintro r ⟨n, x, z, _, rfl⟩
  exact Finset.sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)

lemma projCrossNorm_le_sum {n : ℕ} (x : Fin n → X) (z : Fin n → F) :
    projCrossNorm X F (∑ i, TensorProduct.tmul ℂ (x i) (z i)) ≤ ∑ i, ‖x i‖ * ‖z i‖ :=
  csInf_le (projCrossNorm_bddBelow _) ⟨n, x, z, rfl, rfl⟩

lemma projCrossNorm_tmul_le (x : X) (z : F) :
    projCrossNorm X F (TensorProduct.tmul ℂ x z) ≤ ‖x‖ * ‖z‖ := by
  have h := projCrossNorm_le_sum (fun _ : Fin 1 => x) (fun _ : Fin 1 => z)
  simpa using h

lemma projCrossNorm_zero : projCrossNorm X F 0 = 0 := by
  apply le_antisymm _ (projCrossNorm_nonneg 0)
  have h := projCrossNorm_le_sum (X := X) (F := F) (n := 0) Fin.elim0 Fin.elim0
  simpa using h

lemma exists_repr_projCrossNorm_lt (t : TensorProduct ℂ X F) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (x : Fin n → X) (z : Fin n → F),
      t = ∑ i, TensorProduct.tmul ℂ (x i) (z i) ∧
      ∑ i, ‖x i‖ * ‖z i‖ < projCrossNorm X F t + ε := by
  have hlt : sInf {r : ℝ | ∃ (n : ℕ) (x : Fin n → X) (z : Fin n → F),
      t = ∑ i, TensorProduct.tmul ℂ (x i) (z i) ∧ r = ∑ i, ‖x i‖ * ‖z i‖} <
      projCrossNorm X F t + ε := by
    change projCrossNorm X F t < projCrossNorm X F t + ε
    linarith
  rcases exists_lt_of_csInf_lt (projCrossNorm_set_nonempty t) hlt with
    ⟨r, ⟨n, x, z, ht, rfl⟩, hr⟩
  exact ⟨n, x, z, ht, hr⟩

lemma projCrossNorm_add_le (t₁ t₂ : TensorProduct ℂ X F) :
    projCrossNorm X F (t₁ + t₂) ≤ projCrossNorm X F t₁ + projCrossNorm X F t₂ := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  rcases exists_repr_projCrossNorm_lt t₁ (half_pos hε) with ⟨n₁, x₁, z₁, ht₁, hlt₁⟩
  rcases exists_repr_projCrossNorm_lt t₂ (half_pos hε) with ⟨n₂, x₂, z₂, ht₂, hlt₂⟩
  have hsum : projCrossNorm X F (t₁ + t₂) ≤
      (∑ i, ‖x₁ i‖ * ‖z₁ i‖) + (∑ i, ‖x₂ i‖ * ‖z₂ i‖) := by
    have h := projCrossNorm_le_sum (Fin.append x₁ x₂) (Fin.append z₁ z₂)
    rw [Fin.sum_univ_add] at h
    have h1 : (∑ i : Fin n₁, TensorProduct.tmul ℂ (Fin.append x₁ x₂ (Fin.castAdd n₂ i))
        (Fin.append z₁ z₂ (Fin.castAdd n₂ i))) = t₁ := by
      simp [Fin.append_left, ht₁]
    have h2 : (∑ i : Fin n₂, TensorProduct.tmul ℂ (Fin.append x₁ x₂ (Fin.natAdd n₁ i))
        (Fin.append z₁ z₂ (Fin.natAdd n₁ i))) = t₂ := by
      simp [Fin.append_right, ht₂]
    have h3 : (∑ i : Fin (n₁ + n₂), ‖Fin.append x₁ x₂ i‖ * ‖Fin.append z₁ z₂ i‖) =
        (∑ i, ‖x₁ i‖ * ‖z₁ i‖) + (∑ i, ‖x₂ i‖ * ‖z₂ i‖) := by
      rw [Fin.sum_univ_add]
      simp [Fin.append_left, Fin.append_right]
    rw [h1, h2, h3] at h
    exact h
  linarith

lemma projCrossNorm_smul_le (c : ℂ) (t : TensorProduct ℂ X F) :
    projCrossNorm X F (c • t) ≤ ‖c‖ * projCrossNorm X F t := by
  by_cases hc : c = 0
  · simp [hc, projCrossNorm_zero]
  have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  refine le_of_forall_pos_le_add fun ε hε => ?_
  rcases exists_repr_projCrossNorm_lt t (div_pos hε hcpos) with ⟨n, x, z, ht, hlt₁⟩
  have hle : projCrossNorm X F (c • t) ≤ ‖c‖ * ∑ i, ‖x i‖ * ‖z i‖ := by
    have h := projCrossNorm_le_sum (fun i => c • x i) z
    have ht' : (∑ i, TensorProduct.tmul ℂ (c • x i) (z i)) = c • t := by
      rw [ht, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [TensorProduct.smul_tmul']
    have hr' : (∑ i, ‖c • x i‖ * ‖z i‖) = ‖c‖ * ∑ i, ‖x i‖ * ‖z i‖ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [norm_smul, mul_assoc]
    rw [ht', hr'] at h
    exact h
  have hmul : ‖c‖ * (∑ i, ‖x i‖ * ‖z i‖) < ‖c‖ * (projCrossNorm X F t + ε / ‖c‖) :=
    mul_lt_mul_of_pos_left hlt₁ hcpos
  have hsimp : ‖c‖ * (projCrossNorm X F t + ε / ‖c‖) = ‖c‖ * projCrossNorm X F t + ε := by
    rw [mul_add, mul_div_cancel₀ _ hcpos.ne']
  linarith

lemma projCrossNorm_smul (c : ℂ) (t : TensorProduct ℂ X F) :
    projCrossNorm X F (c • t) = ‖c‖ * projCrossNorm X F t := by
  by_cases hc : c = 0
  · simp [hc, projCrossNorm_zero]
  apply le_antisymm (projCrossNorm_smul_le c t)
  have h := projCrossNorm_smul_le c⁻¹ (c • t)
  rw [inv_smul_smul₀ hc, norm_inv] at h
  have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have h' := mul_le_mul_of_nonneg_left h hcpos.le
  rw [← mul_assoc, mul_inv_cancel₀ hcpos.ne', one_mul] at h'
  exact h'

lemma projCrossNorm_neg (t : TensorProduct ℂ X F) :
    projCrossNorm X F (-t) = projCrossNorm X F t := by
  simpa using projCrossNorm_smul (-1 : ℂ) t

lemma projCrossNorm_map_le {F' : Type u} [NormedAddCommGroup F'] [NormedSpace ℂ F']
    (f : X →L[ℂ] Y) (g : F →L[ℂ] F') (t : TensorProduct ℂ X F) :
    projCrossNorm Y F' (TensorProduct.map f.toLinearMap g.toLinearMap t) ≤
      ‖f‖ * ‖g‖ * projCrossNorm X F t := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set M := ‖f‖ * ‖g‖ + 1
  have hM : 0 < M := by positivity
  rcases exists_repr_projCrossNorm_lt t (div_pos hε hM) with ⟨n, x, z, ht, hlt₁⟩
  have hle : projCrossNorm Y F' (TensorProduct.map f.toLinearMap g.toLinearMap t) ≤
      ‖f‖ * ‖g‖ * ∑ i, ‖x i‖ * ‖z i‖ := by
    have h := projCrossNorm_le_sum (fun i => f (x i)) (fun i => g (z i))
    have ht' : (∑ i, TensorProduct.tmul ℂ (f (x i)) (g (z i))) =
        TensorProduct.map f.toLinearMap g.toLinearMap t := by
      rw [ht, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rfl
    rw [ht'] at h
    refine h.trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    calc ‖f (x i)‖ * ‖g (z i)‖
      _ ≤ (‖f‖ * ‖x i‖) * (‖g‖ * ‖z i‖) :=
        mul_le_mul (f.le_opNorm _) (g.le_opNorm _) (norm_nonneg _) (by positivity)
      _ = ‖f‖ * ‖g‖ * (‖x i‖ * ‖z i‖) := by ring
  have hfg_nn : 0 ≤ ‖f‖ * ‖g‖ := by positivity
  have h1 : ‖f‖ * ‖g‖ * (∑ i, ‖x i‖ * ‖z i‖) ≤ ‖f‖ * ‖g‖ * (projCrossNorm X F t + ε / M) :=
    mul_le_mul_of_nonneg_left hlt₁.le hfg_nn
  have h2 : ‖f‖ * ‖g‖ * (ε / M) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ hM]
    nlinarith
  linarith

lemma modProjTensorNorm_set_nonempty (actX : X → A → X) (actF : A → F → F)
    (t : TensorProduct ℂ X F) :
    {r : ℝ | ∃ b ∈ balancingSubmodule actX actF, r = projCrossNorm X F (t - b)}.Nonempty :=
  ⟨projCrossNorm X F t, 0, Submodule.zero_mem _, by simp⟩

lemma modProjTensorNorm_bddBelow (actX : X → A → X) (actF : A → F → F)
    (t : TensorProduct ℂ X F) :
    BddBelow {r : ℝ | ∃ b ∈ balancingSubmodule actX actF, r = projCrossNorm X F (t - b)} := by
  refine ⟨0, ?_⟩
  rintro r ⟨b, _, rfl⟩
  exact projCrossNorm_nonneg _

lemma modProjTensorNorm_nonneg (actX : X → A → X) (actF : A → F → F)
    (t : TensorProduct ℂ X F) : 0 ≤ modProjTensorNorm actX actF t := by
  unfold modProjTensorNorm
  refine Real.sInf_nonneg ?_
  rintro r ⟨b, _, rfl⟩
  exact projCrossNorm_nonneg _

lemma modProjTensorNorm_le_projCrossNorm (actX : X → A → X) (actF : A → F → F)
    (t : TensorProduct ℂ X F) : modProjTensorNorm actX actF t ≤ projCrossNorm X F t :=
  csInf_le (modProjTensorNorm_bddBelow actX actF t) ⟨0, Submodule.zero_mem _, by simp⟩

lemma modProjTensorNorm_le_of_mem (actX : X → A → X) (actF : A → F → F)
    (t : TensorProduct ℂ X F) {b : TensorProduct ℂ X F}
    (hb : b ∈ balancingSubmodule actX actF) :
    modProjTensorNorm actX actF t ≤ projCrossNorm X F (t - b) :=
  csInf_le (modProjTensorNorm_bddBelow actX actF t) ⟨b, hb, rfl⟩

lemma exists_bal_modProjTensorNorm_lt (actX : X → A → X) (actF : A → F → F)
    (t : TensorProduct ℂ X F) {ε : ℝ} (hε : 0 < ε) :
    ∃ b ∈ balancingSubmodule actX actF,
      projCrossNorm X F (t - b) < modProjTensorNorm actX actF t + ε := by
  have hlt : sInf {r : ℝ | ∃ b ∈ balancingSubmodule actX actF, r = projCrossNorm X F (t - b)} <
      modProjTensorNorm actX actF t + ε := by
    change modProjTensorNorm actX actF t < modProjTensorNorm actX actF t + ε
    linarith
  rcases exists_lt_of_csInf_lt (modProjTensorNorm_set_nonempty actX actF t) hlt with
    ⟨r, ⟨b, hb, rfl⟩, hr⟩
  exact ⟨b, hb, hr⟩

lemma modProjTensorNorm_eq_zero_of_mem (actX : X → A → X) (actF : A → F → F)
    {b : TensorProduct ℂ X F} (hb : b ∈ balancingSubmodule actX actF) :
    modProjTensorNorm actX actF b = 0 := by
  apply le_antisymm _ (modProjTensorNorm_nonneg actX actF b)
  calc modProjTensorNorm actX actF b
    _ ≤ projCrossNorm X F (b - b) := modProjTensorNorm_le_of_mem actX actF b hb
    _ = 0 := by simp [projCrossNorm_zero]

lemma modProjTensorNorm_zero (actX : X → A → X) (actF : A → F → F) :
    modProjTensorNorm actX actF 0 = 0 :=
  modProjTensorNorm_eq_zero_of_mem actX actF (Submodule.zero_mem _)

lemma modProjTensorNorm_add_le (actX : X → A → X) (actF : A → F → F)
    (t₁ t₂ : TensorProduct ℂ X F) :
    modProjTensorNorm actX actF (t₁ + t₂) ≤
      modProjTensorNorm actX actF t₁ + modProjTensorNorm actX actF t₂ := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  rcases exists_bal_modProjTensorNorm_lt actX actF t₁ (half_pos hε) with ⟨b₁, hb₁, hlt₁⟩
  rcases exists_bal_modProjTensorNorm_lt actX actF t₂ (half_pos hε) with ⟨b₂, hb₂, hlt₂⟩
  have hle : modProjTensorNorm actX actF (t₁ + t₂) ≤
      projCrossNorm X F (t₁ - b₁) + projCrossNorm X F (t₂ - b₂) := by
    calc modProjTensorNorm actX actF (t₁ + t₂)
      _ ≤ projCrossNorm X F ((t₁ + t₂) - (b₁ + b₂)) :=
        modProjTensorNorm_le_of_mem actX actF _ (Submodule.add_mem _ hb₁ hb₂)
      _ = projCrossNorm X F ((t₁ - b₁) + (t₂ - b₂)) := by abel_nf
      _ ≤ projCrossNorm X F (t₁ - b₁) + projCrossNorm X F (t₂ - b₂) := projCrossNorm_add_le _ _
  linarith

lemma modProjTensorNorm_smul_le (actX : X → A → X) (actF : A → F → F)
    (c : ℂ) (t : TensorProduct ℂ X F) :
    modProjTensorNorm actX actF (c • t) ≤ ‖c‖ * modProjTensorNorm actX actF t := by
  by_cases hc : c = 0
  · simp [hc, modProjTensorNorm_zero]
  have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  refine le_of_forall_pos_le_add fun ε hε => ?_
  rcases exists_bal_modProjTensorNorm_lt actX actF t (div_pos hε hcpos) with ⟨b, hb, hlt₁⟩
  have hle : modProjTensorNorm actX actF (c • t) ≤ ‖c‖ * projCrossNorm X F (t - b) := by
    calc modProjTensorNorm actX actF (c • t)
      _ ≤ projCrossNorm X F (c • t - c • b) :=
        modProjTensorNorm_le_of_mem actX actF _ (Submodule.smul_mem _ c hb)
      _ = projCrossNorm X F (c • (t - b)) := by rw [smul_sub]
      _ = ‖c‖ * projCrossNorm X F (t - b) := projCrossNorm_smul c (t - b)
  have hmul : ‖c‖ * projCrossNorm X F (t - b) < ‖c‖ * (modProjTensorNorm actX actF t + ε / ‖c‖) :=
    mul_lt_mul_of_pos_left hlt₁ hcpos
  have hsimp : ‖c‖ * (modProjTensorNorm actX actF t + ε / ‖c‖) =
      ‖c‖ * modProjTensorNorm actX actF t + ε := by
    rw [mul_add, mul_div_cancel₀ _ hcpos.ne']
  linarith

lemma modProjTensorNorm_smul (actX : X → A → X) (actF : A → F → F)
    (c : ℂ) (t : TensorProduct ℂ X F) :
    modProjTensorNorm actX actF (c • t) = ‖c‖ * modProjTensorNorm actX actF t := by
  by_cases hc : c = 0
  · simp [hc, modProjTensorNorm_zero]
  apply le_antisymm (modProjTensorNorm_smul_le actX actF c t)
  have h := modProjTensorNorm_smul_le actX actF c⁻¹ (c • t)
  rw [inv_smul_smul₀ hc, norm_inv] at h
  have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have h' := mul_le_mul_of_nonneg_left h hcpos.le
  rw [← mul_assoc, mul_inv_cancel₀ hcpos.ne', one_mul] at h'
  exact h'

lemma modProjTensorNorm_neg (actX : X → A → X) (actF : A → F → F)
    (t : TensorProduct ℂ X F) :
    modProjTensorNorm actX actF (-t) = modProjTensorNorm actX actF t := by
  simpa using modProjTensorNorm_smul actX actF (-1 : ℂ) t

lemma norm_lift_le_projCrossNorm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (B : X →ₗ[ℂ] F →ₗ[ℂ] E) {M : ℝ} (hM : 0 ≤ M)
    (hB : ∀ x z, ‖B x z‖ ≤ M * ‖x‖ * ‖z‖) (t : TensorProduct ℂ X F) :
    ‖TensorProduct.lift B t‖ ≤ M * projCrossNorm X F t := by
  have hle : ∀ r ∈ {r : ℝ | ∃ (n : ℕ) (x : Fin n → X) (z : Fin n → F),
      t = ∑ i, TensorProduct.tmul ℂ (x i) (z i) ∧ r = ∑ i, ‖x i‖ * ‖z i‖},
      ‖TensorProduct.lift B t‖ ≤ M * r := by
    rintro r ⟨n, x, z, rfl, rfl⟩
    rw [map_sum, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [TensorProduct.lift.tmul, ← mul_assoc]
    exact hB (x i) (z i)
  by_cases hM0 : M = 0
  · subst hM0
    rcases projCrossNorm_set_nonempty t with ⟨r, hr⟩
    have := hle r hr
    simpa using this
  have hMpos : 0 < M := lt_of_le_of_ne hM (Ne.symm hM0)
  rw [← div_le_iff₀' hMpos]
  exact le_csInf (projCrossNorm_set_nonempty t) fun r hr => (div_le_iff₀' hMpos).mpr (hle r hr)

lemma lift_eq_zero_of_mem_balancing {E : Type*} [AddCommGroup E] [Module ℂ E]
    (actX : X → A → X) (actF : A → F → F)
    (B : X →ₗ[ℂ] F →ₗ[ℂ] E)
    (hbal : ∀ x a z, B (actX x a) z = B x (actF a z))
    {b : TensorProduct ℂ X F} (hb : b ∈ balancingSubmodule actX actF) :
    TensorProduct.lift B b = 0 := by
  have hle : balancingSubmodule actX actF ≤ LinearMap.ker (TensorProduct.lift B) := by
    unfold balancingSubmodule
    rw [Submodule.span_le]
    rintro t ⟨x, a, z, rfl⟩
    simp [LinearMap.mem_ker, hbal x a z]
  exact hle hb

lemma norm_lift_le_modProjTensorNorm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (actX : X → A → X) (actF : A → F → F)
    (B : X →ₗ[ℂ] F →ₗ[ℂ] E) {M : ℝ} (hM : 0 ≤ M)
    (hB : ∀ x z, ‖B x z‖ ≤ M * ‖x‖ * ‖z‖)
    (hbal : ∀ x a z, B (actX x a) z = B x (actF a z))
    (t : TensorProduct ℂ X F) :
    ‖TensorProduct.lift B t‖ ≤ M * modProjTensorNorm actX actF t := by
  have hle : ∀ r ∈ {r : ℝ | ∃ b ∈ balancingSubmodule actX actF, r = projCrossNorm X F (t - b)},
      ‖TensorProduct.lift B t‖ ≤ M * r := by
    rintro r ⟨b, hb, rfl⟩
    have heq : TensorProduct.lift B t = TensorProduct.lift B (t - b) := by
      rw [map_sub, lift_eq_zero_of_mem_balancing actX actF B hbal hb, sub_zero]
    rw [heq]
    exact norm_lift_le_projCrossNorm B hM hB (t - b)
  by_cases hM0 : M = 0
  · subst hM0
    rcases modProjTensorNorm_set_nonempty actX actF t with ⟨r, hr⟩
    have := hle r hr
    simpa using this
  have hMpos : 0 < M := lt_of_le_of_ne hM (Ne.symm hM0)
  rw [← div_le_iff₀' hMpos]
  exact le_csInf (modProjTensorNorm_set_nonempty actX actF t) fun r hr =>
    (div_le_iff₀' hMpos).mpr (hle r hr)

/-- Wrapper carrying the module projective tensor seminorm on `TensorProduct ℂ X F`. -/
structure ModTensorWrap (actX : X → A → X) (actF : A → F → F) where
  val : TensorProduct ℂ X F

namespace ModTensorWrap

variable {actX : X → A → X} {actF : A → F → F}

instance : Zero (ModTensorWrap actX actF) := ⟨⟨0⟩⟩
instance : Add (ModTensorWrap actX actF) := ⟨fun u v => ⟨u.val + v.val⟩⟩
instance : Neg (ModTensorWrap actX actF) := ⟨fun u => ⟨-u.val⟩⟩
instance : Sub (ModTensorWrap actX actF) := ⟨fun u v => ⟨u.val - v.val⟩⟩
instance : SMul ℕ (ModTensorWrap actX actF) := ⟨fun n u => ⟨n • u.val⟩⟩
instance : SMul ℤ (ModTensorWrap actX actF) := ⟨fun n u => ⟨n • u.val⟩⟩
instance : SMul ℂ (ModTensorWrap actX actF) := ⟨fun c u => ⟨c • u.val⟩⟩

lemma ext {u v : ModTensorWrap actX actF} (h : u.val = v.val) : u = v := by
  cases u; cases v; congr

instance : AddCommGroup (ModTensorWrap actX actF) where
  add_assoc a b c := ext (add_assoc a.val b.val c.val)
  zero_add a := ext (zero_add a.val)
  add_zero a := ext (add_zero a.val)
  nsmul := (· • ·)
  nsmul_zero a := ext (zero_nsmul a.val)
  nsmul_succ n a := ext (succ_nsmul a.val n)
  zsmul := (· • ·)
  zsmul_zero' a := ext (zero_zsmul a.val)
  zsmul_succ' n a := ext (by
    show ((n.succ : ℤ) • a.val) = ((n : ℤ) • a.val) + a.val
    rw [Nat.cast_succ, add_zsmul, one_zsmul])
  zsmul_neg' n a := ext (by
    show (Int.negSucc n • a.val) = -(((n + 1 : ℕ) : ℤ) • a.val)
    rw [Int.negSucc_eq, neg_zsmul, Nat.cast_add, Nat.cast_one])
  neg_add_cancel a := ext (neg_add_cancel a.val)
  add_comm a b := ext (add_comm a.val b.val)
  sub_eq_add_neg a b := ext (sub_eq_add_neg a.val b.val)

noncomputable instance : SeminormedAddCommGroup (ModTensorWrap actX actF) where
  toAddCommGroup := inferInstance
  norm u := modProjTensorNorm actX actF u.val
  dist u v := modProjTensorNorm actX actF (u.val - v.val)
  dist_self u := by simp [modProjTensorNorm_zero]
  dist_comm u v := by
    have h : u.val - v.val = -(v.val - u.val) := by abel
    rw [h, modProjTensorNorm_neg]
  dist_triangle u v w := by
    have h : u.val - w.val = (u.val - v.val) + (v.val - w.val) := by abel
    rw [h]
    exact modProjTensorNorm_add_le actX actF _ _
  dist_eq u v := by
    change modProjTensorNorm actX actF (u.val - v.val) = modProjTensorNorm actX actF (-u.val + v.val)
    have h : u.val - v.val = -(-u.val + v.val) := by abel
    rw [h, modProjTensorNorm_neg]

noncomputable instance : NormedSpace ℂ (ModTensorWrap actX actF) where
  one_smul a := ext (one_smul ℂ a.val)
  mul_smul c d a := ext (mul_smul c d a.val)
  smul_zero c := ext (smul_zero c)
  smul_add c a b := ext (smul_add c a.val b.val)
  add_smul c d a := ext (add_smul c d a.val)
  zero_smul a := ext (zero_smul ℂ a.val)
  norm_smul_le c u := by
    change modProjTensorNorm actX actF (c • u.val) ≤ ‖c‖ * modProjTensorNorm actX actF u.val
    exact (modProjTensorNorm_smul actX actF c u.val).le

lemma norm_mk (t : TensorProduct ℂ X F) :
    ‖(⟨t⟩ : ModTensorWrap actX actF)‖ = modProjTensorNorm actX actF t := rfl

end ModTensorWrap

/-- The completed Banach module projective tensor product `X ⊗̂_A F` in universe `u`. -/
abbrev ModTensorSpace (actX : X → A → X) (actF : A → F → F) : Type u :=
  UniformSpace.Completion (SeparationQuotient (ModTensorWrap actX actF))

/-- Canonical linear map `X ⊗_ℂ F →ₗ[ℂ] ModTensorSpace actX actF`. -/
noncomputable def modTensorIncl (actX : X → A → X) (actF : A → F → F) :
    TensorProduct ℂ X F →ₗ[ℂ] ModTensorSpace actX actF where
  toFun t :=
    UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ)
      (SeparationQuotient.mk (⟨t⟩ : ModTensorWrap actX actF))
  map_add' t₁ t₂ := by
    change UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ)
        (SeparationQuotient.mk ((⟨t₁⟩ : ModTensorWrap actX actF) + ⟨t₂⟩)) = _
    rw [SeparationQuotient.mk_add, map_add]
  map_smul' c t := by
    change UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ)
        (SeparationQuotient.mk (c • (⟨t⟩ : ModTensorWrap actX actF))) = _
    rw [SeparationQuotient.mk_smul, map_smul]
    rfl

lemma isModuleProjectiveTensor_modTensorSpace (actX : X → A → X) (actF : A → F → F) :
    IsModuleProjectiveTensor actX actF (ModTensorSpace actX actF) (modTensorIncl actX actF) := by
  refine ⟨inferInstance, ?_, ?_⟩
  · have h1 : DenseRange (UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ)
        (E := SeparationQuotient (ModTensorWrap actX actF))) :=
      UniformSpace.Completion.denseRange_coe
    have h2 : Function.Surjective (fun t : TensorProduct ℂ X F =>
        SeparationQuotient.mk (⟨t⟩ : ModTensorWrap actX actF)) := by
      intro q
      obtain ⟨⟨t⟩, rfl⟩ := SeparationQuotient.surjective_mk q
      exact ⟨t, rfl⟩
    exact h1.comp h2.denseRange (UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ)).continuous
  · intro t
    change ‖UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ)
      (SeparationQuotient.mk (⟨t⟩ : ModTensorWrap actX actF))‖ = _
    rw [LinearIsometry.norm_map, SeparationQuotient.norm_mk, ModTensorWrap.norm_mk]

/-- Extension of a bounded linear map from `TensorProduct ℂ X F` to any `IsModuleProjectiveTensor`. -/
lemma exists_clm_of_isModuleProjectiveTensor
    {actX : X → A → X} {actF : A → F → F}
    {TX : Type u} [NormedAddCommGroup TX] [NormedSpace ℂ TX]
    {ιX : TensorProduct ℂ X F →ₗ[ℂ] TX}
    (hTX : IsModuleProjectiveTensor actX actF TX ιX)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (L : TensorProduct ℂ X F →ₗ[ℂ] E) {C : ℝ} (hC : 0 ≤ C)
    (hL : ∀ t, ‖L t‖ ≤ C * modProjTensorNorm actX actF t) :
    ∃ op : TX →L[ℂ] E, (∀ t, op (ιX t) = L t) ∧ ‖op‖ ≤ C := by
  have hker : ∀ t₁ t₂, ιX t₁ = ιX t₂ → L t₁ = L t₂ := by
    intro t₁ t₂ h
    have h0 : ‖ιX (t₁ - t₂)‖ = 0 := by rw [map_sub, h, sub_self, norm_zero]
    rw [hTX.2.2] at h0
    have h1 : ‖L (t₁ - t₂)‖ ≤ 0 := by simpa [h0] using hL (t₁ - t₂)
    exact sub_eq_zero.mp (by rw [← map_sub]; exact norm_le_zero_iff.mp h1)
  let rng : Submodule ℂ TX := LinearMap.range ιX
  have hmem : ∀ u : rng, ∃ t : TensorProduct ℂ X F, ιX t = u.1 := fun u => u.2
  let f₀ : rng →ₗ[ℂ] E :=
    { toFun := fun u => L (hmem u).choose
      map_add' := fun u v => by
        have h : ιX ((hmem u).choose + (hmem v).choose) = ιX (hmem (u + v)).choose := by
          rw [map_add, (hmem u).choose_spec, (hmem v).choose_spec, (hmem (u + v)).choose_spec]
          rfl
        rw [← map_add, hker _ _ h]
      map_smul' := fun c u => by
        have h : ιX (c • (hmem u).choose) = ιX (hmem (c • u)).choose := by
          rw [map_smul, (hmem u).choose_spec, (hmem (c • u)).choose_spec]
          rfl
        change L (hmem (c • u)).choose = c • L (hmem u).choose
        rw [← map_smul, ← hker _ _ h] }
  have hf₀_apply : ∀ t, f₀ ⟨ιX t, ⟨t, rfl⟩⟩ = L t := fun t =>
    hker _ _ (hmem ⟨ιX t, ⟨t, rfl⟩⟩).choose_spec
  have hf₀_bound : ∀ u : rng, ‖f₀ u‖ ≤ C * ‖u‖ := by
    rintro ⟨_, t, rfl⟩
    rw [hf₀_apply t]
    exact (hL t).trans_eq (by rw [← hTX.2.2 t]; rfl)
  let fL : rng →L[ℂ] E := f₀.mkContinuous C hf₀_bound
  have hdense : DenseRange (rng.subtypeL : rng →L[ℂ] TX) := by
    have hrng : Set.range (rng.subtypeL : rng →L[ℂ] TX) = Set.range ιX := by
      ext u; simp [rng]
    rw [DenseRange, hrng]
    exact hTX.2.1
  have huind : IsUniformInducing (rng.subtypeL : rng →L[ℂ] TX) :=
    (isometry_subtype_coe : Isometry (rng.subtypeL : rng → TX)).isUniformInducing
  let op : TX →L[ℂ] E := ContinuousLinearMap.extend fL rng.subtypeL
  refine ⟨op, ?_, ?_⟩
  · intro t
    have h := ContinuousLinearMap.extend_eq fL hdense huind ⟨ιX t, ⟨t, rfl⟩⟩
    change op (rng.subtypeL ⟨ιX t, ⟨t, rfl⟩⟩) = L t
    rw [h]
    exact hf₀_apply t
  · refine ContinuousLinearMap.opNorm_le_bound _ hC fun u => ?_
    have hcl : IsClosed {u : TX | ‖op u‖ ≤ C * ‖u‖} :=
      isClosed_le (continuous_norm.comp op.continuous) (continuous_const.mul continuous_norm)
    have hsub : Set.range ιX ⊆ {u : TX | ‖op u‖ ≤ C * ‖u‖} := by
      rintro _ ⟨t, rfl⟩
      have h := ContinuousLinearMap.extend_eq fL hdense huind ⟨ιX t, ⟨t, rfl⟩⟩
      change ‖op (rng.subtypeL ⟨ιX t, ⟨t, rfl⟩⟩)‖ ≤ C * ‖ιX t‖
      rw [h]
      exact hf₀_bound ⟨ιX t, ⟨t, rfl⟩⟩
    exact hcl.closure_subset_iff.mpr hsub (hTX.2.1.closure_eq ▸ Set.mem_univ u)

end ProjectiveTensor

section ForwardDirection

section MultiplicityBasics

variable {S : Type u} [TopologicalSpace S] [MeasurableSpace S]

lemma hasMultiplicityAtLeast_mono {μ : Measure S} {s : S} {m n : ℕ}
    (hmn : m ≤ n) (h : HasMultiplicityAtLeast μ s n) :
    HasMultiplicityAtLeast μ s m := by
  rcases h with ⟨E, hEm, hEd, hEp⟩
  refine ⟨fun i => E (Fin.castLE hmn i), fun i => hEm _, ?_, fun i U hU hs => hEp _ U hU hs⟩
  intro i j hij
  exact hEd (by intro heq; exact hij (Fin.castLE_injective hmn heq))

lemma hasInftyMultiplicityAtLeast_mono {μ : Measure S} {m n : ℕ}
    (hmn : m ≤ n) (h : HasInftyMultiplicityAtLeast μ n) :
    HasInftyMultiplicityAtLeast μ m := by
  rcases h with ⟨E, hEm, hEd, hEp⟩
  refine ⟨fun i => E (Fin.castLE hmn i), fun i => hEm _, ?_, fun i L hL => hEp _ L hL⟩
  intro i j hij
  exact hEd (by intro heq; exact hij (Fin.castLE_injective hmn heq))

lemma hasMultiplicityAtLeast_of_essentialMultiplicity_eq_top {μ : Measure S} {s : S}
    (h : essentialMultiplicity μ s = ⊤) (n : ℕ) : HasMultiplicityAtLeast μ s n := by
  by_contra hn
  have hle : essentialMultiplicity μ s ≤ (n : ℕ∞) := by
    unfold essentialMultiplicity
    refine sSup_le ?_
    rintro m ⟨k, rfl, hk⟩
    have hkn : k ≤ n := by
      by_contra hlt
      exact hn (hasMultiplicityAtLeast_mono (Nat.le_of_not_ge hlt) hk)
    exact_mod_cast hkn
  rw [h] at hle
  exact absurd (top_le_iff.mp hle) WithTop.coe_ne_top

lemma hasInftyMultiplicityAtLeast_of_eq_top {μ : Measure S}
    (h : essentialMultiplicityAtInfty μ = ⊤) (n : ℕ) : HasInftyMultiplicityAtLeast μ n := by
  by_contra hn
  have hle : essentialMultiplicityAtInfty μ ≤ (n : ℕ∞) := by
    unfold essentialMultiplicityAtInfty
    refine sSup_le ?_
    rintro m ⟨k, rfl, hk⟩
    have hkn : k ≤ n := by
      by_contra hlt
      exact hn (hasInftyMultiplicityAtLeast_mono (Nat.le_of_not_ge hlt) hk)
    exact_mod_cast hkn
  rw [h] at hle
  exact absurd (top_le_iff.mp hle) WithTop.coe_ne_top

end MultiplicityBasics

section Khintchine

def bSignR (b : Bool) : ℝ := if b then 1 else -1

def bSignC (b : Bool) : ℂ := (bSignR b : ℂ)

lemma norm_bSignC (b : Bool) : ‖bSignC b‖ = 1 := by
  cases b <;> simp [bSignC, bSignR]

lemma bSignR_sq (b : Bool) : bSignR b ^ 2 = 1 := by
  cases b <;> simp [bSignR]

/-- Average over `Fin n → Bool`. -/
noncomputable def boolAvg (n : ℕ) (f : (Fin n → Bool) → ℝ) : ℝ :=
  ((2 : ℝ) ^ n)⁻¹ * ∑ δ : Fin n → Bool, f δ

lemma boolAvg_nonneg {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : ∀ δ, 0 ≤ f δ) :
    0 ≤ boolAvg n f :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun δ _ => hf δ)

lemma boolAvg_mono {n : ℕ} {f g : (Fin n → Bool) → ℝ} (hfg : ∀ δ, f δ ≤ g δ) :
    boolAvg n f ≤ boolAvg n g :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun δ _ => hfg δ) (by positivity)

lemma boolAvg_const (n : ℕ) (c : ℝ) : boolAvg n (fun _ => c) = c := by
  unfold boolAvg
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, inv_mul_cancel_left₀ (by positivity)]

lemma boolAvg_succ {n : ℕ} (f : (Fin (n + 1) → Bool) → ℝ) :
    boolAvg (n + 1) f =
      (boolAvg n (fun δ => f (Fin.cons true δ)) + boolAvg n (fun δ => f (Fin.cons false δ))) / 2 := by
  unfold boolAvg
  let e : Bool × (Fin n → Bool) ≃ (Fin (n + 1) → Bool) := (Fin.consEquiv (fun _ => Bool))
  have hsum : ∑ δ : Fin (n + 1) → Bool, f δ =
      (∑ δ : Fin n → Bool, f (Fin.cons true δ)) + (∑ δ : Fin n → Bool, f (Fin.cons false δ)) := by
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_bool]
    rfl
  rw [hsum, pow_succ]
  ring

lemma rademacher_sq_avg : ∀ {n : ℕ} (a : Fin n → ℝ),
    boolAvg n (fun δ => (∑ j : Fin n, bSignR (δ j) * a j) ^ 2) = ∑ j : Fin n, (a j) ^ 2
  | 0, a => by simp [boolAvg]
  | n + 1, a => by
    rw [boolAvg_succ]
    have hsplit : ∀ (b : Bool) (δ : Fin n → Bool),
        (∑ j : Fin (n + 1), bSignR (Fin.cons (α := fun _ => Bool) b δ j) * a j) =
          bSignR b * a 0 + ∑ j : Fin n, bSignR (δ j) * a j.succ := fun b δ => by
      rw [Fin.sum_univ_succ]
      simp [Fin.cons_zero, Fin.cons_succ]
    simp_rw [hsplit]
    have havg : (boolAvg n (fun δ => (bSignR true * a 0 + ∑ j : Fin n, bSignR (δ j) * a j.succ) ^ 2) +
        boolAvg n (fun δ => (bSignR false * a 0 + ∑ j : Fin n, bSignR (δ j) * a j.succ) ^ 2)) / 2 =
        boolAvg n (fun δ => (a 0) ^ 2 + (∑ j : Fin n, bSignR (δ j) * a j.succ) ^ 2) := by
      unfold boolAvg
      rw [← mul_add, ← Finset.sum_add_distrib]
      have hpt : ∀ δ : Fin n → Bool,
          (bSignR true * a 0 + ∑ j : Fin n, bSignR (δ j) * a j.succ) ^ 2 +
          (bSignR false * a 0 + ∑ j : Fin n, bSignR (δ j) * a j.succ) ^ 2 =
          2 * ((a 0) ^ 2 + (∑ j : Fin n, bSignR (δ j) * a j.succ) ^ 2) := fun δ => by
        simp only [bSignR, ↓reduceIte, Bool.false_eq_true]; ring
      simp_rw [hpt, ← Finset.mul_sum]
      ring
    rw [havg]
    have hadd : boolAvg n (fun δ => (a 0) ^ 2 + (∑ j : Fin n, bSignR (δ j) * a j.succ) ^ 2) =
        boolAvg n (fun _ => (a 0) ^ 2) +
        boolAvg n (fun δ => (∑ j : Fin n, bSignR (δ j) * a j.succ) ^ 2) := by
      unfold boolAvg; rw [Finset.sum_add_distrib, mul_add]
    rw [hadd, boolAvg_const, rademacher_sq_avg (fun j => a j.succ), Fin.sum_univ_succ]

lemma rademacher_fourth_avg_le : ∀ {n : ℕ} (a : Fin n → ℝ),
    boolAvg n (fun δ => (∑ j : Fin n, bSignR (δ j) * a j) ^ 4) ≤
      3 * (∑ j : Fin n, (a j) ^ 2) ^ 2
  | 0, a => by simp [boolAvg]
  | n + 1, a => by
    rw [boolAvg_succ]
    have hsplit : ∀ (b : Bool) (δ : Fin n → Bool),
        (∑ j : Fin (n + 1), bSignR (Fin.cons (α := fun _ => Bool) b δ j) * a j) =
          bSignR b * a 0 + ∑ j : Fin n, bSignR (δ j) * a j.succ := fun b δ => by
      rw [Fin.sum_univ_succ]
      simp [Fin.cons_zero, Fin.cons_succ]
    simp_rw [hsplit]
    have havg : (boolAvg n (fun δ => (bSignR true * a 0 + ∑ j : Fin n, bSignR (δ j) * a j.succ) ^ 4) +
        boolAvg n (fun δ => (bSignR false * a 0 + ∑ j : Fin n, bSignR (δ j) * a j.succ) ^ 4)) / 2 =
        boolAvg n (fun δ => (a 0) ^ 4 + 6 * (a 0) ^ 2 * (∑ j : Fin n, bSignR (δ j) * a j.succ) ^ 2 +
          (∑ j : Fin n, bSignR (δ j) * a j.succ) ^ 4) := by
      unfold boolAvg
      rw [← mul_add, ← Finset.sum_add_distrib]
      have hpt : ∀ δ : Fin n → Bool,
          (bSignR true * a 0 + ∑ j : Fin n, bSignR (δ j) * a j.succ) ^ 4 +
          (bSignR false * a 0 + ∑ j : Fin n, bSignR (δ j) * a j.succ) ^ 4 =
          2 * ((a 0) ^ 4 + 6 * (a 0) ^ 2 * (∑ j : Fin n, bSignR (δ j) * a j.succ) ^ 2 +
            (∑ j : Fin n, bSignR (δ j) * a j.succ) ^ 4) := fun δ => by
        simp only [bSignR, ↓reduceIte, Bool.false_eq_true]; ring
      simp_rw [hpt, ← Finset.mul_sum]
      ring
    rw [havg]
    have hexpand : boolAvg n (fun δ => (a 0) ^ 4 +
          6 * (a 0) ^ 2 * (∑ j : Fin n, bSignR (δ j) * a j.succ) ^ 2 +
          (∑ j : Fin n, bSignR (δ j) * a j.succ) ^ 4) =
        boolAvg n (fun _ => (a 0) ^ 4) +
        6 * (a 0) ^ 2 * boolAvg n (fun δ => (∑ j : Fin n, bSignR (δ j) * a j.succ) ^ 2) +
        boolAvg n (fun δ => (∑ j : Fin n, bSignR (δ j) * a j.succ) ^ 4) := by
      unfold boolAvg
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    rw [hexpand, boolAvg_const, rademacher_sq_avg (fun j => a j.succ), Fin.sum_univ_succ]
    have ih := rademacher_fourth_avg_le (fun j => a j.succ)
    have h0 : 0 ≤ (a 0) ^ 4 := by positivity
    nlinarith

lemma boolAvg_sq_le_three_abs_sq {n : ℕ} (f : (Fin n → Bool) → ℝ)
    (h4 : boolAvg n (fun δ => (f δ) ^ 4) ≤ 3 * (boolAvg n (fun δ => (f δ) ^ 2)) ^ 2) :
    boolAvg n (fun δ => (f δ) ^ 2) ≤ 3 * (boolAvg n (fun δ => |f δ|)) ^ 2 := by
  set E1 := boolAvg n (fun δ => |f δ|)
  set E2 := boolAvg n (fun δ => (f δ) ^ 2)
  set E3 := boolAvg n (fun δ => |f δ| ^ 3)
  set E4 := boolAvg n (fun δ => (f δ) ^ 4)
  have hE1 : 0 ≤ E1 := boolAvg_nonneg fun _ => abs_nonneg _
  have hE2 : 0 ≤ E2 := boolAvg_nonneg fun _ => sq_nonneg _
  have hE3 : 0 ≤ E3 := boolAvg_nonneg fun _ => by positivity
  have hE4 : 0 ≤ E4 := boolAvg_nonneg fun _ => by positivity
  have hcs1 : E2 ^ 2 ≤ E1 * E3 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n → Bool))
      (fun δ => Real.sqrt |f δ|) (fun δ => |f δ| * Real.sqrt |f δ|)
    have hlhs : ∑ δ : Fin n → Bool, Real.sqrt |f δ| * (|f δ| * Real.sqrt |f δ|) =
        ∑ δ : Fin n → Bool, (f δ) ^ 2 := by
      refine Finset.sum_congr rfl fun δ _ => ?_
      have hsq : Real.sqrt |f δ| * Real.sqrt |f δ| = |f δ| := Real.mul_self_sqrt (abs_nonneg _)
      calc Real.sqrt |f δ| * (|f δ| * Real.sqrt |f δ|)
        _ = |f δ| * (Real.sqrt |f δ| * Real.sqrt |f δ|) := by ring
        _ = |f δ| * |f δ| := by rw [hsq]
        _ = (f δ) ^ 2 := by rw [← sq, sq_abs]
    have hrhs1 : ∑ δ : Fin n → Bool, (Real.sqrt |f δ|) ^ 2 = ∑ δ : Fin n → Bool, |f δ| :=
      Finset.sum_congr rfl fun δ _ => Real.sq_sqrt (abs_nonneg _)
    have hrhs2 : ∑ δ : Fin n → Bool, (|f δ| * Real.sqrt |f δ|) ^ 2 =
        ∑ δ : Fin n → Bool, |f δ| ^ 3 := by
      refine Finset.sum_congr rfl fun δ _ => ?_
      rw [mul_pow, Real.sq_sqrt (abs_nonneg _)]
      ring
    rw [hlhs, hrhs1, hrhs2] at h
    dsimp only [E1, E2, E3, boolAvg]
    have hpos : (0 : ℝ) ≤ (((2 : ℝ) ^ n)⁻¹) ^ 2 := by positivity
    calc (((2 : ℝ) ^ n)⁻¹ * ∑ δ, f δ ^ 2) ^ 2
      _ = (((2 : ℝ) ^ n)⁻¹) ^ 2 * (∑ δ, f δ ^ 2) ^ 2 := by ring
      _ ≤ (((2 : ℝ) ^ n)⁻¹) ^ 2 * ((∑ δ, |f δ|) * ∑ δ, |f δ| ^ 3) :=
        mul_le_mul_of_nonneg_left h hpos
      _ = (((2 : ℝ) ^ n)⁻¹ * ∑ δ, |f δ|) * (((2 : ℝ) ^ n)⁻¹ * ∑ δ, |f δ| ^ 3) := by ring
  have hcs2 : E3 ^ 2 ≤ E2 * E4 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n → Bool))
      (fun δ => |f δ|) (fun δ => (f δ) ^ 2)
    have hlhs : ∑ δ : Fin n → Bool, |f δ| * (f δ) ^ 2 = ∑ δ : Fin n → Bool, |f δ| ^ 3 := by
      refine Finset.sum_congr rfl fun δ _ => ?_
      rw [← sq_abs (f δ)]; ring
    have hrhs1 : ∑ δ : Fin n → Bool, |f δ| ^ 2 = ∑ δ : Fin n → Bool, (f δ) ^ 2 :=
      Finset.sum_congr rfl fun δ _ => sq_abs _
    have hrhs2 : ∑ δ : Fin n → Bool, ((f δ) ^ 2) ^ 2 = ∑ δ : Fin n → Bool, (f δ) ^ 4 :=
      Finset.sum_congr rfl fun δ _ => by ring
    rw [hlhs, hrhs1, hrhs2] at h
    dsimp only [E2, E3, E4, boolAvg]
    have hpos : (0 : ℝ) ≤ (((2 : ℝ) ^ n)⁻¹) ^ 2 := by positivity
    calc (((2 : ℝ) ^ n)⁻¹ * ∑ δ, |f δ| ^ 3) ^ 2
      _ = (((2 : ℝ) ^ n)⁻¹) ^ 2 * (∑ δ, |f δ| ^ 3) ^ 2 := by ring
      _ ≤ (((2 : ℝ) ^ n)⁻¹) ^ 2 * ((∑ δ, f δ ^ 2) * ∑ δ, f δ ^ 4) :=
        mul_le_mul_of_nonneg_left h hpos
      _ = (((2 : ℝ) ^ n)⁻¹ * ∑ δ, f δ ^ 2) * (((2 : ℝ) ^ n)⁻¹ * ∑ δ, f δ ^ 4) := by ring
  have hpow4 : E2 ^ 4 ≤ E1 ^ 2 * (E2 * E4) := by
    have h1 : (E2 ^ 2) ^ 2 ≤ (E1 * E3) ^ 2 := by nlinarith
    have h2 : (E1 * E3) ^ 2 = E1 ^ 2 * E3 ^ 2 := by ring
    have h3 : E1 ^ 2 * E3 ^ 2 ≤ E1 ^ 2 * (E2 * E4) :=
      mul_le_mul_of_nonneg_left hcs2 (sq_nonneg _)
    linarith [show E2 ^ 4 = (E2 ^ 2) ^ 2 by ring]
  have hcomb : E2 ^ 4 ≤ 3 * E1 ^ 2 * E2 ^ 3 := by
    calc E2 ^ 4
      _ ≤ E1 ^ 2 * (E2 * E4) := hpow4
      _ ≤ E1 ^ 2 * (E2 * (3 * E2 ^ 2)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 hE2) (sq_nonneg _)
      _ = 3 * E1 ^ 2 * E2 ^ 3 := by ring
  by_cases hE20 : E2 = 0
  · rw [hE20]; positivity
  have hE2pos : 0 < E2 := lt_of_le_of_ne hE2 (Ne.symm hE20)
  have hcube : 0 < E2 ^ 3 := by positivity
  nlinarith

lemma khintchine_complex {n : ℕ} (v : Fin n → ℂ) :
    Real.sqrt (∑ j : Fin n, ‖v j‖ ^ 2) ≤
      Real.sqrt 6 * boolAvg n (fun δ => ‖∑ j : Fin n, bSignC (δ j) * v j‖) := by
  have hre := boolAvg_sq_le_three_abs_sq (fun δ => ∑ j : Fin n, bSignR (δ j) * (v j).re)
    (by rw [rademacher_sq_avg]; exact rademacher_fourth_avg_le _)
  have him := boolAvg_sq_le_three_abs_sq (fun δ => ∑ j : Fin n, bSignR (δ j) * (v j).im)
    (by rw [rademacher_sq_avg]; exact rademacher_fourth_avg_le _)
  rw [rademacher_sq_avg] at hre him
  have hre_le : boolAvg n (fun δ => |∑ j : Fin n, bSignR (δ j) * (v j).re|) ≤
      boolAvg n (fun δ => ‖∑ j : Fin n, bSignC (δ j) * v j‖) := by
    refine boolAvg_mono fun δ => ?_
    have heq : (∑ j : Fin n, bSignC (δ j) * v j).re = ∑ j : Fin n, bSignR (δ j) * (v j).re := by
      simp [bSignC]
    rw [← heq]
    exact Complex.abs_re_le_norm _
  have him_le : boolAvg n (fun δ => |∑ j : Fin n, bSignR (δ j) * (v j).im|) ≤
      boolAvg n (fun δ => ‖∑ j : Fin n, bSignC (δ j) * v j‖) := by
    refine boolAvg_mono fun δ => ?_
    have heq : (∑ j : Fin n, bSignC (δ j) * v j).im = ∑ j : Fin n, bSignR (δ j) * (v j).im := by
      simp [bSignC]
    rw [← heq]
    exact Complex.abs_im_le_norm _
  have hsum_sq : ∑ j : Fin n, ‖v j‖ ^ 2 =
      (∑ j : Fin n, (v j).re ^ 2) + (∑ j : Fin n, (v j).im ^ 2) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have havg_nn : 0 ≤ boolAvg n (fun δ => ‖∑ j : Fin n, bSignC (δ j) * v j‖) :=
    boolAvg_nonneg fun _ => norm_nonneg _
  have hre_nn : 0 ≤ boolAvg n (fun δ => |∑ j : Fin n, bSignR (δ j) * (v j).re|) :=
    boolAvg_nonneg fun _ => abs_nonneg _
  have him_nn : 0 ≤ boolAvg n (fun δ => |∑ j : Fin n, bSignR (δ j) * (v j).im|) :=
    boolAvg_nonneg fun _ => abs_nonneg _
  have hsq_bound : ∑ j : Fin n, ‖v j‖ ^ 2 ≤
      6 * (boolAvg n (fun δ => ‖∑ j : Fin n, bSignC (δ j) * v j‖)) ^ 2 := by
    rw [hsum_sq]
    nlinarith
  calc Real.sqrt (∑ j : Fin n, ‖v j‖ ^ 2)
    _ ≤ Real.sqrt (6 * (boolAvg n (fun δ => ‖∑ j : Fin n, bSignC (δ j) * v j‖)) ^ 2) :=
      Real.sqrt_le_sqrt hsq_bound
    _ = Real.sqrt 6 * boolAvg n (fun δ => ‖∑ j : Fin n, bSignC (δ j) * v j‖) := by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq havg_nn]

end Khintchine

section RademacherSpaces

abbrev RadY (n : ℕ) : Type u := ULift.{u} ((Fin n → Bool) → ℂ)

def radVec (n : ℕ) (j : Fin n) : RadY.{u} n :=
  ULift.up (fun ε => bSignC (ε j))

lemma norm_radVec {n : ℕ} (j : Fin n) : ‖radVec.{u} n j‖ = 1 := by
  change ‖(fun ε : Fin n → Bool => bSignC (ε j))‖ = 1
  rw [Pi.norm_def]
  have hle : ∀ ε : Fin n → Bool, ‖bSignC (ε j)‖₊ = 1 := fun ε => by
    rw [← NNReal.coe_inj, coe_nnnorm, NNReal.coe_one, norm_bSignC]
  simp only [hle, Finset.sup_const Finset.univ_nonempty, NNReal.coe_one]

lemma sum_norm_le_two_norm_radVec {n : ℕ} (c : Fin n → ℂ) :
    ∑ j : Fin n, ‖c j‖ ≤ 2 * ‖∑ j : Fin n, c j • radVec.{u} n j‖ := by
  let x : (Fin n → Bool) → ℂ := (∑ j : Fin n, c j • radVec.{u} n j).down
  have hx_eval : ∀ ε : Fin n → Bool, x ε = ∑ j : Fin n, c j * bSignC (ε j) := fun ε => by
    let ev : RadY.{u} n →+ ℂ :=
      { toFun := fun y => y.down ε
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    change ev (∑ j : Fin n, c j • radVec.{u} n j) = _
    rw [map_sum]
    rfl
  have hnorm : ‖∑ j : Fin n, c j • radVec.{u} n j‖ = ‖x‖ := rfl
  rw [hnorm]
  let εre : Fin n → Bool := fun j => decide (0 ≤ (c j).re)
  let εim : Fin n → Bool := fun j => decide (0 ≤ (c j).im)
  have hre : ∑ j : Fin n, |(c j).re| ≤ ‖x‖ := by
    have h1 : (x εre).re = ∑ j : Fin n, |(c j).re| := by
      rw [hx_eval, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [bSignC, bSignR, εre, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero]
      by_cases h : 0 ≤ (c j).re
      · simp [h, abs_of_nonneg h]
      · simp [h, abs_of_neg (lt_of_not_ge h)]
    rw [← h1]
    exact (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans (norm_le_pi_norm x εre))
  have him : ∑ j : Fin n, |(c j).im| ≤ ‖x‖ := by
    have h1 : (x εim).im = ∑ j : Fin n, |(c j).im| := by
      rw [hx_eval, Complex.im_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [bSignC, bSignR, εim, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero]
      by_cases h : 0 ≤ (c j).im
      · simp [h, abs_of_nonneg h]
      · simp [h, abs_of_neg (lt_of_not_ge h)]
    rw [← h1]
    exact (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans (norm_le_pi_norm x εim))
  calc ∑ j : Fin n, ‖c j‖
    _ ≤ ∑ j : Fin n, (|(c j).re| + |(c j).im|) :=
      Finset.sum_le_sum fun j _ => Complex.norm_le_abs_re_add_abs_im (c j)
    _ = (∑ j : Fin n, |(c j).re|) + (∑ j : Fin n, |(c j).im|) := Finset.sum_add_distrib
    _ ≤ 2 * ‖x‖ := by linarith

noncomputable def radSubmodule (n : ℕ) : Submodule ℂ (RadY.{u} n) :=
  Submodule.span ℂ (Set.range (radVec.{u} n))

noncomputable def radCoord (n : ℕ) (j : Fin n) : RadY.{u} n →ₗ[ℂ] ℂ where
  toFun y := ((2 : ℂ) ^ n)⁻¹ * ∑ ε : Fin n → Bool, bSignC (ε j) * y.down ε
  map_add' y₁ y₂ := by
    simp only [ULift.add_down, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c y := by
    simp only [ULift.smul_down, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ε _ => by ring

lemma radCoord_radVec {n : ℕ} (i j : Fin n) :
    radCoord.{u} n i (radVec.{u} n j) = if i = j then 1 else 0 := by
  simp only [radCoord, LinearMap.coe_mk, AddHom.coe_mk, radVec]
  by_cases hij : i = j
  · subst hij
    have h1 : ∀ ε : Fin n → Bool, bSignC (ε i) * bSignC (ε i) = 1 := fun ε => by
      cases ε i <;> simp [bSignC, bSignR]
    simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat, ↓reduceIte]
    exact inv_mul_cancel₀ (pow_ne_zero n (by norm_num : (2 : ℂ) ≠ 0))
  · simp only [hij, ↓reduceIte]
    have h0 : ∑ ε : Fin n → Bool, bSignC (ε i) * bSignC (ε j) = 0 := by
      let flip : (Fin n → Bool) ≃ (Fin n → Bool) :=
        { toFun := fun ε => Function.update ε i (!(ε i))
          invFun := fun ε => Function.update ε i (!(ε i))
          left_inv := fun ε => by ext k; by_cases hk : k = i <;> simp [hk]
          right_inv := fun ε => by ext k; by_cases hk : k = i <;> simp [hk] }
      have hneg : ∑ ε : Fin n → Bool, bSignC (ε i) * bSignC (ε j) =
          -(∑ ε : Fin n → Bool, bSignC (ε i) * bSignC (ε j)) := by
        conv_lhs => rw [← Equiv.sum_comp flip]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun ε _ => ?_
        have h1 : flip ε i = !(ε i) := by simp [flip]
        have h2 : flip ε j = ε j := by simp [flip, Ne.symm hij]
        rw [h1, h2]
        cases ε i <;> simp [bSignC, bSignR]
      have h2 : (2 : ℂ) * (∑ ε : Fin n → Bool, bSignC (ε i) * bSignC (ε j)) = 0 := by
        rw [two_mul]; exact add_eq_zero_iff_eq_neg.mpr hneg
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    rw [h0, mul_zero]

lemma radSubmodule_repr {n : ℕ} {x : RadY.{u} n} (hx : x ∈ radSubmodule.{u} n) :
    x = ∑ j : Fin n, radCoord.{u} n j x • radVec.{u} n j := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    rcases hy with ⟨j, rfl⟩
    simp [radCoord_radVec]
  | zero => simp
  | add y z _ _ ihy ihz =>
    conv_lhs => rw [ihy, ihz]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_add, add_smul]
  | smul c y _ ihy =>
    conv_lhs => rw [ihy]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_assoc]

lemma sum_norm_radCoord_le {n : ℕ} {x : RadY.{u} n} (hx : x ∈ radSubmodule.{u} n) :
    ∑ j : Fin n, ‖radCoord.{u} n j x‖ ≤ 2 * ‖x‖ := by
  have h := sum_norm_le_two_norm_radVec (fun j => radCoord.{u} n j x)
  rwa [← radSubmodule_repr hx] at h

abbrev LinfFin (n : ℕ) : Type u := ULift.{u} (Fin n → ℂ)

def linfBasis (n : ℕ) (j : Fin n) : LinfFin.{u} n :=
  ULift.up (Pi.single j 1)

lemma projCrossNorm_rademacher_le (n : ℕ) :
    projCrossNorm (RadY.{u} n) (LinfFin.{u} n)
      (∑ j : Fin n, TensorProduct.tmul ℂ (radVec.{u} n j) (linfBasis.{u} n j)) ≤
      Real.sqrt (6 * (n : ℝ)) := by
  let u : TensorProduct ℂ (RadY.{u} n) (LinfFin.{u} n) :=
    ∑ j : Fin n, TensorProduct.tmul ℂ (radVec.{u} n j) (linfBasis.{u} n j)
  let zeroActX : RadY.{u} n → ULift.{u} Unit → RadY.{u} n := fun _ _ => 0
  let zeroActF : ULift.{u} Unit → LinfFin.{u} n → LinfFin.{u} n := fun _ _ => 0
  have hbal0 : balancingSubmodule zeroActX zeroActF = ⊥ := by
    unfold balancingSubmodule
    rw [Submodule.span_eq_bot]
    rintro t ⟨x, a, z, rfl⟩
    simp [zeroActX, zeroActF]
  have hmod_eq : ∀ t : TensorProduct ℂ (RadY.{u} n) (LinfFin.{u} n),
      modProjTensorNorm zeroActX zeroActF t = projCrossNorm (RadY.{u} n) (LinfFin.{u} n) t := by
    intro t
    unfold modProjTensorNorm
    have hset : {r : ℝ | ∃ b ∈ balancingSubmodule zeroActX zeroActF,
        r = projCrossNorm (RadY.{u} n) (LinfFin.{u} n) (t - b)} =
        {projCrossNorm (RadY.{u} n) (LinfFin.{u} n) t} := by
      ext r
      simp [hbal0]
    rw [hset, csInf_singleton]
  let P := SeparationQuotient (ModTensorWrap zeroActX zeroActF)
  let q : TensorProduct ℂ (RadY.{u} n) (LinfFin.{u} n) →ₗ[ℂ] P :=
    { toFun := fun t => SeparationQuotient.mk ⟨t⟩
      map_add' := fun t₁ t₂ => SeparationQuotient.mk_add _ _
      map_smul' := fun c t => SeparationQuotient.mk_smul c _ }
  have hq_norm : ∀ t, ‖q t‖ = projCrossNorm (RadY.{u} n) (LinfFin.{u} n) t := fun t => by
    change ‖SeparationQuotient.mk (⟨t⟩ : ModTensorWrap zeroActX zeroActF)‖ = _
    rw [SeparationQuotient.norm_mk, ModTensorWrap.norm_mk, hmod_eq]
  obtain ⟨Λ, hΛ_norm, hΛ_u⟩ := exists_dual_vector'' ℂ (q u)
  rw [hq_norm u] at hΛ_u
  let T : Fin n → (Fin n → Bool) → ℂ :=
    fun j ε => Λ (q (TensorProduct.tmul ℂ (ULift.up (Pi.single ε (1 : ℂ))) (linfBasis.{u} n j)))
  have hΛ_tmul : ∀ (y : RadY.{u} n) (w : LinfFin.{u} n),
      Λ (q (TensorProduct.tmul ℂ y w)) =
        ∑ ε : Fin n → Bool, y.down ε * ∑ j : Fin n, w.down j * T j ε := by
    intro y w
    have hy : y = ∑ ε : Fin n → Bool, y.down ε • ULift.up (Pi.single ε (1 : ℂ)) := by
      ext ε
      let ev : RadY.{u} n →+ ℂ := ⟨⟨fun v => v.down ε, rfl⟩, fun _ _ => rfl⟩
      change ev y = ev (∑ ε' : Fin n → Bool, y.down ε' • ULift.up (Pi.single ε' (1 : ℂ)))
      rw [map_sum]
      simp [ev, Pi.single_apply]
    have hw : w = ∑ j : Fin n, w.down j • linfBasis.{u} n j := by
      ext j
      let ev : LinfFin.{u} n →+ ℂ := ⟨⟨fun v => v.down j, rfl⟩, fun _ _ => rfl⟩
      change ev w = ev (∑ j' : Fin n, w.down j' • linfBasis.{u} n j')
      rw [map_sum]
      simp [ev, linfBasis, Pi.single_apply]
    conv_lhs => rw [hy, hw]
    rw [TensorProduct.sum_tmul, map_sum, map_sum]
    refine Finset.sum_congr rfl fun ε _ => ?_
    rw [← TensorProduct.smul_tmul', TensorProduct.tmul_sum, map_smul, map_smul, map_sum, map_sum,
      smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [TensorProduct.tmul_smul, map_smul, map_smul, smul_eq_mul]
  have hΛ_bound : ∀ δ : Fin n → Bool,
      ∑ ε : Fin n → Bool, ‖∑ j : Fin n, bSignC (δ j) * T j ε‖ ≤ 1 := by
    intro δ
    let w : LinfFin.{u} n := ULift.up (fun j => bSignC (δ j))
    have hw_norm : ‖w‖ ≤ 1 := by
      change ‖(fun j : Fin n => bSignC (δ j))‖ ≤ 1
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro j; rw [norm_bSignC]
    let y : RadY.{u} n := ULift.up (fun ε =>
      let z := ∑ j : Fin n, bSignC (δ j) * T j ε
      if z = 0 then 0 else star z / (‖z‖ : ℂ))
    have hy_norm : ‖y‖ ≤ 1 := by
      change ‖y.down‖ ≤ 1
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro ε
      dsimp only [y]
      split_ifs with hz
      · simp
      · rw [norm_div, norm_star, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr hz)]
    have hval : Λ (q (TensorProduct.tmul ℂ y w)) =
        ((∑ ε : Fin n → Bool, ‖∑ j : Fin n, bSignC (δ j) * T j ε‖ : ℝ) : ℂ) := by
      rw [hΛ_tmul, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun ε _ => ?_
      dsimp only [y, w]
      set z := ∑ j : Fin n, bSignC (δ j) * T j ε
      split_ifs with hz
      · simp [hz]
      · have hnz : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
        rw [div_mul_eq_mul_div, Complex.star_def, Complex.conj_mul',
          ← Complex.ofReal_pow, sq, Complex.ofReal_mul, mul_div_cancel_left₀ _ hnz]
    have hle1 : ‖Λ (q (TensorProduct.tmul ℂ y w))‖ ≤ 1 := by
      calc ‖Λ (q (TensorProduct.tmul ℂ y w))‖
        _ ≤ ‖Λ‖ * ‖q (TensorProduct.tmul ℂ y w)‖ := Λ.le_opNorm _
        _ = ‖Λ‖ * projCrossNorm (RadY.{u} n) (LinfFin.{u} n) (TensorProduct.tmul ℂ y w) := by
          rw [hq_norm]
        _ ≤ 1 * (‖y‖ * ‖w‖) :=
          mul_le_mul hΛ_norm (projCrossNorm_tmul_le y w) (projCrossNorm_nonneg _) zero_le_one
        _ ≤ 1 * (1 * 1) := by gcongr
        _ = 1 := by norm_num
    rw [hval, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)] at hle1
    exact hle1
  have hΛ_u_eq : Λ (q u) = ∑ ε : Fin n → Bool, ∑ j : Fin n, bSignC (ε j) * T j ε := by
    dsimp only [u]
    rw [map_sum, map_sum]
    simp_rw [hΛ_tmul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ε _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [radVec, linfBasis, Pi.single_apply]
  have hnorm_u : projCrossNorm (RadY.{u} n) (LinfFin.{u} n) u = ‖Λ (q u)‖ := by
    rw [hΛ_u, RCLike.norm_ofReal, abs_of_nonneg (projCrossNorm_nonneg _)]
  rw [hnorm_u, hΛ_u_eq]
  calc ‖∑ ε : Fin n → Bool, ∑ j : Fin n, bSignC (ε j) * T j ε‖
    _ ≤ ∑ ε : Fin n → Bool, ‖∑ j : Fin n, bSignC (ε j) * T j ε‖ := norm_sum_le _ _
    _ ≤ ∑ ε : Fin n → Bool,
        Real.sqrt (n : ℝ) * Real.sqrt (∑ j : Fin n, ‖T j ε‖ ^ 2) := by
      refine Finset.sum_le_sum fun ε _ => ?_
      calc ‖∑ j : Fin n, bSignC (ε j) * T j ε‖
        _ ≤ ∑ j : Fin n, ‖bSignC (ε j) * T j ε‖ := norm_sum_le _ _
        _ = ∑ j : Fin n, 1 * ‖T j ε‖ := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [norm_mul, norm_bSignC]
        _ ≤ Real.sqrt (n : ℝ) * Real.sqrt (∑ j : Fin n, ‖T j ε‖ ^ 2) := by
          have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
            (fun _ => (1 : ℝ)) (fun j => ‖T j ε‖)
          simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_one] at hcs
          have hnn : 0 ≤ ∑ j : Fin n, 1 * ‖T j ε‖ :=
            Finset.sum_nonneg fun _ _ => by positivity
          rw [← Real.sqrt_sq hnn, ← Real.sqrt_mul (Nat.cast_nonneg n)]
          exact Real.sqrt_le_sqrt hcs
    _ ≤ ∑ ε : Fin n → Bool,
        Real.sqrt (n : ℝ) * (Real.sqrt 6 * boolAvg n (fun δ => ‖∑ j : Fin n, bSignC (δ j) * T j ε‖)) := by
      refine Finset.sum_le_sum fun ε _ =>
        mul_le_mul_of_nonneg_left (khintchine_complex (fun j => T j ε)) (Real.sqrt_nonneg _)
    _ = Real.sqrt (6 * (n : ℝ)) *
        boolAvg n (fun δ => ∑ ε : Fin n → Bool, ‖∑ j : Fin n, bSignC (δ j) * T j ε‖) := by
      rw [Real.sqrt_mul (by norm_num), mul_comm (Real.sqrt 6) (Real.sqrt (n : ℝ))]
      unfold boolAvg
      simp_rw [← mul_assoc]
      rw [← Finset.mul_sum]
      congr 1
      exact Finset.sum_comm
    _ ≤ Real.sqrt (6 * (n : ℝ)) * boolAvg n (fun _ => 1) :=
      mul_le_mul_of_nonneg_left (boolAvg_mono hΛ_bound) (Real.sqrt_nonneg _)
    _ = Real.sqrt (6 * (n : ℝ)) := by rw [boolAvg_const, mul_one]

end RademacherSpaces

section SeparatingFunctionals

variable {S : Type u} [MeasurableSpace S]

lemma indicator_memLp_top {μ : Measure S} [IsFiniteMeasure μ]
    {E : Set S} (hE : MeasurableSet E) :
    MemLp (E.indicator (fun _ => (1 : ℂ))) ∞ μ :=
  memLp_indicator_const ∞ hE (1 : ℂ) (Or.inr (measure_ne_top μ E))

noncomputable def indLp (μ : Measure S) [IsFiniteMeasure μ] {E : Set S} (hE : MeasurableSet E) :
    Lp ℂ ∞ μ :=
  indicatorConstLp ∞ hE (measure_ne_top μ E) (1 : ℂ)

lemma coeFn_indLp (μ : Measure S) [IsFiniteMeasure μ] {E : Set S} (hE : MeasurableSet E) :
    (indLp μ hE : S → ℂ) =ᵐ[μ] E.indicator (fun _ => (1 : ℂ)) :=
  indicatorConstLp_coeFn

lemma coeFn_finset_sum_Lp {ι : Type*} {μ : Measure S} (s : Finset ι) (f : ι → Lp ℂ ∞ μ) :
    ((∑ i ∈ s, f i : Lp ℂ ∞ μ) : S → ℂ) =ᵐ[μ] fun x => ∑ i ∈ s, (f i : S → ℂ) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℂ ∞ μ] with x hx
    simpa using hx
  | insert a s ha ih =>
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with x h1 h2
    rw [Finset.sum_insert ha, h1, Pi.add_apply, h2, Finset.sum_insert ha]

lemma ae_norm_le_norm_Lp {μ : Measure S} (g : Lp ℂ ∞ μ) :
    ∀ᵐ x ∂μ, ‖(g : S → ℂ) x‖ ≤ ‖g‖ := by
  have h1 : ∀ᵐ x ∂μ, ‖(g : S → ℂ) x‖ₑ ≤ eLpNorm (g : S → ℂ) ∞ μ := ae_le_eLpNormEssSup
  have hne : eLpNorm (g : S → ℂ) ∞ μ ≠ ⊤ := (Lp.memLp g).eLpNorm_ne_top
  filter_upwards [h1] with x hx
  have h2 : (‖(g : S → ℂ) x‖ₑ).toReal ≤ (eLpNorm (g : S → ℂ) ∞ μ).toReal :=
    ENNReal.toReal_mono hne hx
  rw [toReal_enorm, ← Lp.norm_def] at h2
  exact h2

lemma coeFn_c0LinftyAction [TopologicalSpace S] [BorelSpace S]
    (μ : Measure S) (f : C₀(S, ℂ)) (g : Lp ℂ ∞ μ) :
    (c0LinftyAction μ f g : S → ℂ) =ᵐ[μ] fun x => f x * g x := by
  unfold c0LinftyAction
  filter_upwards [Lp.coeFn_lpSMul (p := ∞) (q := ∞) (r := ∞)
      ((BoundedContinuousFunction.memLp_top (μ := μ) f.toBCF).toLp f.toBCF) g,
    (BoundedContinuousFunction.memLp_top (μ := μ) f.toBCF).coeFn_toLp] with x hx1 hx2
  simpa [hx2] using hx1

lemma norm_le_of_ae_bound_top {μ : Measure S} {g : Lp ℂ ∞ μ} {C : ℝ} (hC : 0 ≤ C)
    (hg : ∀ᵐ x ∂μ, ‖(g : S → ℂ) x‖ ≤ C) : ‖g‖ ≤ C := by
  rw [Lp.norm_def, eLpNorm_exponent_top]
  have h1 : eLpNormEssSup (g : S → ℂ) μ ≤ ENNReal.ofReal C :=
    eLpNormEssSup_le_of_ae_bound hg
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h1).trans_eq (ENNReal.toReal_ofReal hC)

lemma norm_sum_indLp_le {μ : Measure S} [IsFiniteMeasure μ] {n : ℕ}
    {E : Fin n → Set S} (hEm : ∀ j, MeasurableSet (E j))
    (hEd : Pairwise (fun i j => Disjoint (E i) (E j))) (w : Fin n → ℂ) :
    ‖∑ j : Fin n, w j • indLp μ (hEm j)‖ ≤ ‖w‖ := by
  refine norm_le_of_ae_bound_top (norm_nonneg w) ?_
  have hsum : ((∑ j : Fin n, w j • indLp μ (hEm j) : Lp ℂ ∞ μ) : S → ℂ) =ᵐ[μ]
      fun x => ∑ j : Fin n, w j * (E j).indicator (fun _ => (1 : ℂ)) x := by
    have h1 : ∀ j : Fin n, ((w j • indLp μ (hEm j) : Lp ℂ ∞ μ) : S → ℂ) =ᵐ[μ]
        fun x => w j * (E j).indicator (fun _ => (1 : ℂ)) x := fun j => by
      filter_upwards [Lp.coeFn_smul (w j) (indLp μ (hEm j)), coeFn_indLp μ (hEm j)] with x hx1 hx2
      simp [hx1, hx2]
    filter_upwards [coeFn_finset_sum_Lp (Finset.univ : Finset (Fin n)) (fun j => w j • indLp μ (hEm j)),
      ae_all_iff.mpr h1] with x hx hx2
    rw [hx]
    exact Finset.sum_congr rfl fun j _ => hx2 j
  filter_upwards [hsum] with x hx
  rw [hx]
  by_cases hex : ∃ j : Fin n, x ∈ E j
  · rcases hex with ⟨j₀, hj₀⟩
    have huniq : ∀ j : Fin n, j ≠ j₀ → x ∉ E j := fun j hj hxE =>
      Set.disjoint_left.mp (hEd hj) hxE hj₀
    have hval : (∑ j : Fin n, w j * (E j).indicator (fun _ => (1 : ℂ)) x) = w j₀ := by
      rw [Finset.sum_eq_single j₀]
      · simp [hj₀]
      · intro j _ hne; simp [huniq j hne]
      · intro h; exact absurd (Finset.mem_univ j₀) h
    rw [hval]
    exact norm_le_pi_norm w j₀
  · push Not at hex
    have hval : (∑ j : Fin n, w j * (E j).indicator (fun _ => (1 : ℂ)) x) = 0 :=
      Finset.sum_eq_zero fun j _ => by simp [hex j]
    rw [hval, norm_zero]
    exact norm_nonneg w

lemma norm_ge_of_pos_measure_set {μ : Measure S} {g : Lp ℂ ∞ μ} {A : Set S} {c : ℝ}
    (hA : 0 < μ A) (hg : ∀ᵐ x ∂μ, x ∈ A → c ≤ ‖g x‖) : c ≤ ‖g‖ := by
  by_contra hlt
  push Not at hlt
  have hle : ∀ᵐ x ∂μ, ‖g x‖ ≤ ‖g‖ := ae_norm_le_norm_Lp g
  have hbad : ∀ᵐ x ∂μ, x ∉ A := by
    filter_upwards [hg, hle] with x h1 h2 hxA
    linarith [h1 hxA]
  have h0 : μ A = 0 := by
    rw [MeasureTheory.ae_iff] at hbad
    simpa using hbad
  exact hA.ne' h0

lemma exists_extension_from_one_and_submodule {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (V : Submodule ℂ E) (e : E) (hdist : ∀ v ∈ V, 1 ≤ ‖e - v‖) :
    ∃ φ : StrongDual ℂ E, ‖φ‖ ≤ 1 ∧ φ e = 1 ∧ ∀ v ∈ V, φ v = 0 := by
  let W : Submodule ℂ E := Submodule.span ℂ {e} ⊔ V
  have hmem : ∀ w : W, ∃ (c : ℂ) (v : E), v ∈ V ∧ w.1 = c • e + v := by
    rintro ⟨w, hw⟩
    rw [Submodule.mem_sup] at hw
    rcases hw with ⟨u, hu, v, hv, rfl⟩
    rw [Submodule.mem_span_singleton] at hu
    rcases hu with ⟨c, rfl⟩
    exact ⟨c, v, hv, rfl⟩
  have hbound : ∀ (c : ℂ) (v : E), v ∈ V → ‖c‖ ≤ ‖c • e + v‖ := by
    intro c v hv
    by_cases hc : c = 0
    · simp [hc]
    have h1 := hdist (-(c⁻¹ • v)) (V.neg_mem (V.smul_mem c⁻¹ hv))
    have h2 : c • (e - -(c⁻¹ • v)) = c • e + v := by
      rw [sub_neg_eq_add, smul_add, smul_inv_smul₀ hc]
    calc ‖c‖ = ‖c‖ * 1 := (mul_one _).symm
      _ ≤ ‖c‖ * ‖e - -(c⁻¹ • v)‖ := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      _ = ‖c • (e - -(c⁻¹ • v))‖ := (norm_smul c _).symm
      _ = ‖c • e + v‖ := by rw [h2]
  have huniq : ∀ {c₁ c₂ : ℂ} {v₁ v₂ : E}, v₁ ∈ V → v₂ ∈ V →
      c₁ • e + v₁ = c₂ • e + v₂ → c₁ = c₂ := by
    intro c₁ c₂ v₁ v₂ hv₁ hv₂ heq
    have h0 : (c₁ - c₂) • e + (v₁ - v₂) = 0 := by
      calc (c₁ - c₂) • e + (v₁ - v₂)
        _ = (c₁ • e + v₁) - (c₂ • e + v₂) := by rw [sub_smul]; abel
        _ = 0 := sub_eq_zero.mpr heq
    have hle := hbound (c₁ - c₂) (v₁ - v₂) (V.sub_mem hv₁ hv₂)
    rw [h0, norm_zero] at hle
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)
  let coeff : W → ℂ := fun w => (hmem w).choose
  let ψ₀ : W →ₗ[ℂ] ℂ :=
    { toFun := coeff
      map_add' := fun w₁ w₂ => by
        rcases (hmem w₁).choose_spec with ⟨v₁, hv₁, hw₁⟩
        rcases (hmem w₂).choose_spec with ⟨v₂, hv₂, hw₂⟩
        rcases (hmem (w₁ + w₂)).choose_spec with ⟨v₃, hv₃, hw₃⟩
        have heq : coeff (w₁ + w₂) • e + v₃ = (coeff w₁ + coeff w₂) • e + (v₁ + v₂) := by
          calc coeff (w₁ + w₂) • e + v₃
            _ = (w₁ + w₂).1 := hw₃.symm
            _ = w₁.1 + w₂.1 := rfl
            _ = (coeff w₁ • e + v₁) + (coeff w₂ • e + v₂) := by rw [hw₁, hw₂]
            _ = (coeff w₁ + coeff w₂) • e + (v₁ + v₂) := by rw [add_smul]; abel
        exact huniq hv₃ (V.add_mem hv₁ hv₂) heq
      map_smul' := fun a w => by
        rcases (hmem w).choose_spec with ⟨v, hv, hw⟩
        rcases (hmem (a • w)).choose_spec with ⟨v', hv', hw'⟩
        have heq : coeff (a • w) • e + v' = (a * coeff w) • e + a • v := by
          calc coeff (a • w) • e + v'
            _ = (a • w).1 := hw'.symm
            _ = a • w.1 := rfl
            _ = a • (coeff w • e + v) := by rw [hw]
            _ = (a * coeff w) • e + a • v := by rw [smul_add, mul_smul]
        exact huniq hv' (V.smul_mem a hv) heq }
  have hψ₀_apply : ∀ (c : ℂ) (v : E) (hv : v ∈ V) (hw : c • e + v ∈ W),
      ψ₀ ⟨c • e + v, hw⟩ = c := by
    intro c v hv hw
    rcases (hmem ⟨c • e + v, hw⟩).choose_spec with ⟨v', hv', heq⟩
    exact huniq hv' hv heq.symm
  have hψ₀_bound : ∀ w : W, ‖ψ₀ w‖ ≤ 1 * ‖w‖ := by
    intro w
    rcases (hmem w).choose_spec with ⟨v, hv, hw⟩
    rw [one_mul]
    calc ‖ψ₀ w‖ = ‖coeff w‖ := rfl
      _ ≤ ‖coeff w • e + v‖ := hbound (coeff w) v hv
      _ = ‖w.1‖ := by rw [← hw]
      _ = ‖w‖ := rfl
  let ψL : StrongDual ℂ W := ψ₀.mkContinuous 1 hψ₀_bound
  obtain ⟨φ, hφ_ext, hφ_norm⟩ := exists_extension_norm_eq W ψL
  refine ⟨φ, ?_, ?_, ?_⟩
  · rw [hφ_norm]
    exact LinearMap.mkContinuous_norm_le _ zero_le_one _
  · have heW : e ∈ W := Submodule.mem_sup_left (Submodule.mem_span_singleton_self e)
    have h1 : φ e = ψL ⟨e, heW⟩ := hφ_ext ⟨e, heW⟩
    have h2 : ψL ⟨e, heW⟩ = ψ₀ ⟨(1 : ℂ) • e + 0, by simpa using heW⟩ := by
      change ψ₀ ⟨e, heW⟩ = _; congr 1; ext; simp
    rw [h1, h2, hψ₀_apply 1 0 V.zero_mem]
  · intro v hv
    have hvW : v ∈ W := Submodule.mem_sup_right hv
    have h1 : φ v = ψL ⟨v, hvW⟩ := hφ_ext ⟨v, hvW⟩
    have h2 : ψL ⟨v, hvW⟩ = ψ₀ ⟨(0 : ℂ) • e + v, by simpa using hvW⟩ := by
      change ψ₀ ⟨v, hvW⟩ = _; congr 1; ext; simp
    rw [h1, h2, hψ₀_apply 0 v hv]

lemma exists_sep_functional_at_pt [TopologicalSpace S] [BorelSpace S]
    {μ : Measure S} [IsFiniteMeasure μ]
    {s : S} {E : Set S} (hE : MeasurableSet E)
    (hpos : ∀ U : Set S, IsOpen U → s ∈ U → 0 < μ (E ∩ U)) :
    ∃ φ : StrongDual ℂ (Lp ℂ ∞ μ),
      ‖φ‖ ≤ 1 ∧
      φ (indLp μ hE) = 1 ∧
      (∀ (E' : Set S) (hE' : MeasurableSet E'), Disjoint E E' → φ (indLp μ hE') = 0) ∧
      (∀ (f : C₀(S, ℂ)) (z : Lp ℂ ∞ μ), φ (c0LinftyAction μ f z) = f s * φ z) := by
  let V₁ : Submodule ℂ (Lp ℂ ∞ μ) :=
    { carrier := {w : Lp ℂ ∞ μ | ∀ᵐ x ∂μ, x ∈ E → w x = 0}
      zero_mem' := by
        change ∀ᵐ x ∂μ, x ∈ E → (0 : Lp ℂ ∞ μ) x = 0
        filter_upwards [Lp.coeFn_zero ℂ ∞ μ] with x hx _; exact hx
      add_mem' := fun {a b} ha hb => by
        change ∀ᵐ x ∂μ, x ∈ E → (a + b : Lp ℂ ∞ μ) x = 0
        filter_upwards [Lp.coeFn_add a b, ha, hb] with x hx1 hx2 hx3 hxE
        rw [hx1, Pi.add_apply, hx2 hxE, hx3 hxE, add_zero]
      smul_mem' := fun c {a} ha => by
        change ∀ᵐ x ∂μ, x ∈ E → (c • a : Lp ℂ ∞ μ) x = 0
        filter_upwards [Lp.coeFn_smul c a, ha] with x hx1 hx2 hxE
        rw [hx1, Pi.smul_apply, hx2 hxE, smul_zero] }
  let V₂ : Submodule ℂ (Lp ℂ ∞ μ) :=
    Submodule.span ℂ {w | ∃ (f : C₀(S, ℂ)) (z : Lp ℂ ∞ μ),
      w = c0LinftyAction μ f z - f s • z}
  let V : Submodule ℂ (Lp ℂ ∞ μ) := V₁ ⊔ V₂
  have hdist : ∀ v ∈ V, 1 ≤ ‖indLp μ hE - v‖ := by
    intro v hv
    rw [Submodule.mem_sup] at hv
    rcases hv with ⟨v₁, hv₁, v₂, hv₂, rfl⟩
    have hv₂_sum : ∃ (m : ℕ) (f : Fin m → C₀(S, ℂ)) (z : Fin m → Lp ℂ ∞ μ),
        v₂ = ∑ r : Fin m, (c0LinftyAction μ (f r) (z r) - f r s • z r) := by
      induction hv₂ using Submodule.span_induction with
      | mem w hw =>
        rcases hw with ⟨f, z, rfl⟩
        exact ⟨1, fun _ => f, fun _ => z, by simp⟩
      | zero => exact ⟨0, Fin.elim0, Fin.elim0, by simp⟩
      | add a b _ _ iha ihb =>
        rcases iha with ⟨m₁, f₁, z₁, rfl⟩
        rcases ihb with ⟨m₂, f₂, z₂, rfl⟩
        refine ⟨m₁ + m₂, Fin.append f₁ f₂, Fin.append z₁ z₂, ?_⟩
        rw [Fin.sum_univ_add]
        simp [Fin.append_left, Fin.append_right]
      | smul c a _ iha =>
        rcases iha with ⟨m, f, z, rfl⟩
        refine ⟨m, f, fun r => c • z r, ?_⟩
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [smul_sub, smul_comm c (f r s) (z r)]
        congr 1
        apply Lp.ext_iff.mpr
        filter_upwards [Lp.coeFn_smul c (c0LinftyAction μ (f r) (z r)),
          coeFn_c0LinftyAction μ (f r) (z r),
          coeFn_c0LinftyAction μ (f r) (c • z r),
          Lp.coeFn_smul c (z r)] with x h1 h2 h3 h4
        simp [h1, h2, h3, h4]; ring
    rcases hv₂_sum with ⟨m, f, z, rfl⟩
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hU : ∀ r : Fin m, ∃ U : Set S, IsOpen U ∧ s ∈ U ∧
        ∀ x ∈ U, ‖f r x - f r s‖ ≤ ε / (((m : ℝ) + 1) * (‖z r‖ + 1)) := by
      intro r
      have hδ : 0 < ε / (((m : ℝ) + 1) * (‖z r‖ + 1)) := by positivity
      have hnhds : {x : S | ‖f r x - f r s‖ < ε / (((m : ℝ) + 1) * (‖z r‖ + 1))} ∈ nhds s := by
        have hcont : ContinuousAt (fun x => ‖f r x - f r s‖) s :=
          ((f r).continuous.sub continuous_const).norm.continuousAt
        exact hcont.preimage_mem_nhds (Iio_mem_nhds (by simpa using hδ))
      rcases mem_nhds_iff.mp hnhds with ⟨U, hUsub, hUopen, hsU⟩
      exact ⟨U, hUopen, hsU, fun x hx => (hUsub hx).le⟩
    choose U hUopen hsU hUbound using hU
    let W : Set S := ⋂ r : Fin m, U r
    have hWopen : IsOpen W := isOpen_iInter_of_finite hUopen
    have hsW : s ∈ W := Set.mem_iInter.mpr hsU
    have hμpos : 0 < μ (E ∩ W) := hpos W hWopen hsW
    have hterm : ∀ r : Fin m, ∀ᵐ x ∂μ, x ∈ E ∩ W →
        ‖(c0LinftyAction μ (f r) (z r) - f r s • z r : Lp ℂ ∞ μ) x‖ ≤ ε / ((m : ℝ) + 1) := by
      intro r
      filter_upwards [Lp.coeFn_sub (c0LinftyAction μ (f r) (z r)) (f r s • z r),
        coeFn_c0LinftyAction μ (f r) (z r), Lp.coeFn_smul (f r s) (z r),
        ae_norm_le_norm_Lp (z r)] with x h1 h2 h3 h4 hxEW
      have hxU : x ∈ U r := Set.mem_iInter.mp hxEW.2 r
      have hval : (c0LinftyAction μ (f r) (z r) - f r s • z r : Lp ℂ ∞ μ) x =
          (f r x - f r s) * z r x := by
        rw [h1, Pi.sub_apply, h2, h3, Pi.smul_apply, smul_eq_mul, sub_mul]
      rw [hval, norm_mul]
      have hbd := hUbound r x hxU
      have hzr : ‖z r x‖ ≤ ‖z r‖ + 1 := by linarith
      calc ‖f r x - f r s‖ * ‖z r x‖
        _ ≤ (ε / (((m : ℝ) + 1) * (‖z r‖ + 1))) * (‖z r‖ + 1) :=
          mul_le_mul hbd hzr (norm_nonneg _) (by positivity)
        _ = ε / ((m : ℝ) + 1) := by
          rw [div_mul_eq_div_div, div_mul_cancel₀ _ (by positivity)]
    have hge : 1 - ε ≤ ‖indLp μ hE - (v₁ + ∑ r : Fin m, (c0LinftyAction μ (f r) (z r) - f r s • z r))‖ := by
      refine norm_ge_of_pos_measure_set hμpos ?_
      filter_upwards [Lp.coeFn_sub (indLp μ hE) (v₁ + ∑ r : Fin m, (c0LinftyAction μ (f r) (z r) - f r s • z r)),
        Lp.coeFn_add v₁ (∑ r : Fin m, (c0LinftyAction μ (f r) (z r) - f r s • z r)),
        coeFn_finset_sum_Lp (Finset.univ : Finset (Fin m))
          (fun r => c0LinftyAction μ (f r) (z r) - f r s • z r),
        coeFn_indLp μ hE, hv₁, ae_all_iff.mpr hterm] with x h1 h2 h3 h4 h5 h6 hxEW
      rw [h1, Pi.sub_apply, h4, Set.indicator_of_mem hxEW.1, h2, Pi.add_apply, h5 hxEW.1, zero_add, h3]
      have hsum_le : ‖∑ r : Fin m, (c0LinftyAction μ (f r) (z r) - f r s • z r : Lp ℂ ∞ μ) x‖ ≤ ε := by
        calc ‖∑ r : Fin m, (c0LinftyAction μ (f r) (z r) - f r s • z r : Lp ℂ ∞ μ) x‖
          _ ≤ ∑ r : Fin m, ‖(c0LinftyAction μ (f r) (z r) - f r s • z r : Lp ℂ ∞ μ) x‖ :=
            norm_sum_le _ _
          _ ≤ ∑ _ : Fin m, (ε / ((m : ℝ) + 1)) := Finset.sum_le_sum fun r _ => h6 r hxEW
          _ = (m : ℝ) * (ε / ((m : ℝ) + 1)) := by simp
          _ ≤ ε := by
            rw [mul_div_assoc', div_le_iff₀ (by positivity)]
            nlinarith
      have htri := norm_sub_norm_le (1 : ℂ)
        (∑ r : Fin m, (c0LinftyAction μ (f r) (z r) - f r s • z r : Lp ℂ ∞ μ) x)
      rw [norm_one] at htri
      linarith
    linarith
  obtain ⟨φ, hφn, hφ1, hφV⟩ := exists_extension_from_one_and_submodule V (indLp μ hE) hdist
  refine ⟨φ, hφn, hφ1, ?_, ?_⟩
  · intro E' hE' hdisj
    refine hφV _ (Submodule.mem_sup_left ?_)
    change ∀ᵐ x ∂μ, x ∈ E → (indLp μ hE' : S → ℂ) x = 0
    filter_upwards [coeFn_indLp μ hE'] with x hx hxE
    rw [hx, Set.indicator_of_notMem (Set.disjoint_left.mp hdisj hxE)]
  · intro f z
    have hmem : c0LinftyAction μ f z - f s • z ∈ V :=
      Submodule.mem_sup_right (Submodule.subset_span ⟨f, z, rfl⟩)
    have h0 := hφV _ hmem
    rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h0
    exact h0

lemma exists_sep_functional_at_infty [TopologicalSpace S] [BorelSpace S]
    {μ : Measure S} [IsFiniteMeasure μ]
    {E : Set S} (hE : MeasurableSet E)
    (hpos : ∀ L : Set S, IsCompact L → 0 < μ (E \ L)) :
    ∃ φ : StrongDual ℂ (Lp ℂ ∞ μ),
      ‖φ‖ ≤ 1 ∧
      φ (indLp μ hE) = 1 ∧
      (∀ (E' : Set S) (hE' : MeasurableSet E'), Disjoint E E' → φ (indLp μ hE') = 0) ∧
      (∀ (f : C₀(S, ℂ)) (z : Lp ℂ ∞ μ), φ (c0LinftyAction μ f z) = 0) := by
  let V₁ : Submodule ℂ (Lp ℂ ∞ μ) :=
    { carrier := {w : Lp ℂ ∞ μ | ∀ᵐ x ∂μ, x ∈ E → w x = 0}
      zero_mem' := by
        change ∀ᵐ x ∂μ, x ∈ E → (0 : Lp ℂ ∞ μ) x = 0
        filter_upwards [Lp.coeFn_zero ℂ ∞ μ] with x hx _; exact hx
      add_mem' := fun {a b} ha hb => by
        change ∀ᵐ x ∂μ, x ∈ E → (a + b : Lp ℂ ∞ μ) x = 0
        filter_upwards [Lp.coeFn_add a b, ha, hb] with x hx1 hx2 hx3 hxE
        rw [hx1, Pi.add_apply, hx2 hxE, hx3 hxE, add_zero]
      smul_mem' := fun c {a} ha => by
        change ∀ᵐ x ∂μ, x ∈ E → (c • a : Lp ℂ ∞ μ) x = 0
        filter_upwards [Lp.coeFn_smul c a, ha] with x hx1 hx2 hxE
        rw [hx1, Pi.smul_apply, hx2 hxE, smul_zero] }
  let V₂ : Submodule ℂ (Lp ℂ ∞ μ) :=
    Submodule.span ℂ {w | ∃ (f : C₀(S, ℂ)) (z : Lp ℂ ∞ μ), w = c0LinftyAction μ f z}
  let V : Submodule ℂ (Lp ℂ ∞ μ) := V₁ ⊔ V₂
  have hdist : ∀ v ∈ V, 1 ≤ ‖indLp μ hE - v‖ := by
    intro v hv
    rw [Submodule.mem_sup] at hv
    rcases hv with ⟨v₁, hv₁, v₂, hv₂, rfl⟩
    have hv₂_sum : ∃ (m : ℕ) (f : Fin m → C₀(S, ℂ)) (z : Fin m → Lp ℂ ∞ μ),
        v₂ = ∑ r : Fin m, c0LinftyAction μ (f r) (z r) := by
      induction hv₂ using Submodule.span_induction with
      | mem w hw =>
        rcases hw with ⟨f, z, rfl⟩
        exact ⟨1, fun _ => f, fun _ => z, by simp⟩
      | zero => exact ⟨0, Fin.elim0, Fin.elim0, by simp⟩
      | add a b _ _ iha ihb =>
        rcases iha with ⟨m₁, f₁, z₁, rfl⟩
        rcases ihb with ⟨m₂, f₂, z₂, rfl⟩
        refine ⟨m₁ + m₂, Fin.append f₁ f₂, Fin.append z₁ z₂, ?_⟩
        rw [Fin.sum_univ_add]
        simp [Fin.append_left, Fin.append_right]
      | smul c a _ iha =>
        rcases iha with ⟨m, f, z, rfl⟩
        refine ⟨m, f, fun r => c • z r, ?_⟩
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        apply Lp.ext_iff.mpr
        filter_upwards [Lp.coeFn_smul c (c0LinftyAction μ (f r) (z r)),
          coeFn_c0LinftyAction μ (f r) (z r),
          coeFn_c0LinftyAction μ (f r) (c • z r),
          Lp.coeFn_smul c (z r)] with x h1 h2 h3 h4
        simp [h1, h2, h3, h4]; ring
    rcases hv₂_sum with ⟨m, f, z, rfl⟩
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hL : ∀ r : Fin m, ∃ L : Set S, IsCompact L ∧
        ∀ x ∉ L, ‖f r x‖ ≤ ε / (((m : ℝ) + 1) * (‖z r‖ + 1)) := by
      intro r
      have hδ : 0 < ε / (((m : ℝ) + 1) * (‖z r‖ + 1)) := by positivity
      have hmem : {x : S | ‖f r x‖ < ε / (((m : ℝ) + 1) * (‖z r‖ + 1))} ∈ Filter.cocompact S := by
        have ht := (f r).zero_at_infty'
        have hball : Metric.ball (0 : ℂ) (ε / (((m : ℝ) + 1) * (‖z r‖ + 1))) ∈ nhds (0 : ℂ) :=
          Metric.ball_mem_nhds 0 hδ
        exact Filter.mem_of_superset (ht hball) fun x hx => by
          simpa [Metric.mem_ball, dist_zero_right] using hx
      rcases Filter.mem_cocompact.mp hmem with ⟨L, hLc, hLsub⟩
      exact ⟨L, hLc, fun x hx => (hLsub hx).le⟩
    choose L hLc hLbound using hL
    let K : Set S := ⋃ r : Fin m, L r
    have hKc : IsCompact K := isCompact_iUnion hLc
    have hμpos : 0 < μ (E \ K) := hpos K hKc
    have hterm : ∀ r : Fin m, ∀ᵐ x ∂μ, x ∈ E \ K →
        ‖(c0LinftyAction μ (f r) (z r) : Lp ℂ ∞ μ) x‖ ≤ ε / ((m : ℝ) + 1) := by
      intro r
      filter_upwards [coeFn_c0LinftyAction μ (f r) (z r),
        ae_norm_le_norm_Lp (z r)] with x h1 h2 hxEK
      have hxL : x ∉ L r := fun hx => hxEK.2 (Set.mem_iUnion.mpr ⟨r, hx⟩)
      rw [h1, norm_mul]
      have hbd := hLbound r x hxL
      have hzr : ‖z r x‖ ≤ ‖z r‖ + 1 := by linarith
      calc ‖f r x‖ * ‖z r x‖
        _ ≤ (ε / (((m : ℝ) + 1) * (‖z r‖ + 1))) * (‖z r‖ + 1) :=
          mul_le_mul hbd hzr (norm_nonneg _) (by positivity)
        _ = ε / ((m : ℝ) + 1) := by
          rw [div_mul_eq_div_div, div_mul_cancel₀ _ (by positivity)]
    have hge : 1 - ε ≤ ‖indLp μ hE - (v₁ + ∑ r : Fin m, c0LinftyAction μ (f r) (z r))‖ := by
      refine norm_ge_of_pos_measure_set hμpos ?_
      filter_upwards [Lp.coeFn_sub (indLp μ hE) (v₁ + ∑ r : Fin m, c0LinftyAction μ (f r) (z r)),
        Lp.coeFn_add v₁ (∑ r : Fin m, c0LinftyAction μ (f r) (z r)),
        coeFn_finset_sum_Lp (Finset.univ : Finset (Fin m)) (fun r => c0LinftyAction μ (f r) (z r)),
        coeFn_indLp μ hE, hv₁, ae_all_iff.mpr hterm] with x h1 h2 h3 h4 h5 h6 hxEK
      rw [h1, Pi.sub_apply, h4, Set.indicator_of_mem hxEK.1, h2, Pi.add_apply, h5 hxEK.1, zero_add, h3]
      have hsum_le : ‖∑ r : Fin m, (c0LinftyAction μ (f r) (z r) : Lp ℂ ∞ μ) x‖ ≤ ε := by
        calc ‖∑ r : Fin m, (c0LinftyAction μ (f r) (z r) : Lp ℂ ∞ μ) x‖
          _ ≤ ∑ r : Fin m, ‖(c0LinftyAction μ (f r) (z r) : Lp ℂ ∞ μ) x‖ := norm_sum_le _ _
          _ ≤ ∑ _ : Fin m, (ε / ((m : ℝ) + 1)) := Finset.sum_le_sum fun r _ => h6 r hxEK
          _ = (m : ℝ) * (ε / ((m : ℝ) + 1)) := by simp
          _ ≤ ε := by
            rw [mul_div_assoc', div_le_iff₀ (by positivity)]
            nlinarith
      have htri := norm_sub_norm_le (1 : ℂ)
        (∑ r : Fin m, (c0LinftyAction μ (f r) (z r) : Lp ℂ ∞ μ) x)
      rw [norm_one] at htri
      linarith
    linarith
  obtain ⟨φ, hφn, hφ1, hφV⟩ := exists_extension_from_one_and_submodule V (indLp μ hE) hdist
  refine ⟨φ, hφn, hφ1, ?_, ?_⟩
  · intro E' hE' hdisj
    refine hφV _ (Submodule.mem_sup_left ?_)
    change ∀ᵐ x ∂μ, x ∈ E → (indLp μ hE' : S → ℂ) x = 0
    filter_upwards [coeFn_indLp μ hE'] with x hx hxE
    rw [hx, Set.indicator_of_notMem (Set.disjoint_left.mp hdisj hxE)]
  · intro f z
    exact hφV _ (Submodule.mem_sup_right (Submodule.subset_span ⟨f, z, rfl⟩))

end SeparatingFunctionals

section StrictFlatnessObstruction

abbrev AllRadIdx : Type u := ULift.{u} (Σ n : ℕ, Fin (n + 1) → Bool)

local instance : TopologicalSpace AllRadIdx.{u} := ⊥
local instance : DiscreteTopology AllRadIdx.{u} := ⟨rfl⟩

abbrev AllRadY : Type u := BoundedContinuousFunction AllRadIdx.{u} ℂ

noncomputable def evalBlock (n : ℕ) : AllRadY.{u} →ₗ[ℂ] RadY.{u} (n + 1) where
  toFun y := ULift.up (fun ε => y (ULift.up ⟨n, ε⟩))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma continuous_evalBlock (n : ℕ) : Continuous (evalBlock.{u} n) := by
  have h1 : Continuous (fun y : AllRadY.{u} => fun ε : Fin (n + 1) → Bool => y (ULift.up ⟨n, ε⟩)) :=
    continuous_pi fun ε =>
      (LipschitzWith.of_dist_le_mul (K := 1) fun y₁ y₂ => by
        simp only [NNReal.coe_one, one_mul]
        exact BoundedContinuousFunction.dist_coe_le_dist
          (ULift.up (⟨n, ε⟩ : Σ k : ℕ, Fin (k + 1) → Bool))).continuous
  exact continuous_induced_rng.mpr h1

lemma norm_evalBlock_le (n : ℕ) (y : AllRadY.{u}) : ‖evalBlock.{u} n y‖ ≤ ‖y‖ := by
  change ‖(fun ε : Fin (n + 1) → Bool => y (ULift.up ⟨n, ε⟩))‖ ≤ ‖y‖
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg y)]
  intro ε
  exact y.norm_coe_le_norm (ULift.up ⟨n, ε⟩)

def allRadXSubmodule : Submodule ℂ AllRadY.{u} where
  carrier := {y : AllRadY.{u} | ∀ n : ℕ, evalBlock.{u} n y ∈ radSubmodule.{u} (n + 1)}
  zero_mem' n := by simp
  add_mem' ha hb n := by rw [map_add]; exact Submodule.add_mem _ (ha n) (hb n)
  smul_mem' c a ha n := by rw [map_smul]; exact Submodule.smul_mem _ c (ha n)

lemma isClosed_allRadXSubmodule : IsClosed (allRadXSubmodule.{u} : Set AllRadY.{u}) := by
  have heq : (allRadXSubmodule.{u} : Set AllRadY.{u}) =
      ⋂ n : ℕ, (evalBlock.{u} n) ⁻¹' (radSubmodule.{u} (n + 1) : Set (RadY.{u} (n + 1))) := by
    ext y
    change (∀ n : ℕ, evalBlock.{u} n y ∈ radSubmodule.{u} (n + 1)) ↔ _
    simp
  rw [heq]
  refine isClosed_iInter fun n => ?_
  have hcl : IsClosed (radSubmodule.{u} (n + 1) : Set (RadY.{u} (n + 1))) :=
    Submodule.closed_of_finiteDimensional _
  exact hcl.preimage (continuous_evalBlock.{u} n)

abbrev AllRadX : Type u := allRadXSubmodule.{u}

instance : CompleteSpace AllRadX.{u} :=
  isClosed_allRadXSubmodule.completeSpace_coe

noncomputable def singleBlock (N : ℕ) : RadY.{u} (N + 1) →L[ℂ] AllRadY.{u} :=
  LinearMap.mkContinuous
    { toFun := fun v =>
        BoundedContinuousFunction.mkOfBound
          ⟨fun i => if h : i.down.1 = N then v.down (h ▸ i.down.2) else 0, continuous_of_discreteTopology⟩
          (2 * ‖v‖) (fun i j => by
            have hbound : ∀ k : AllRadIdx.{u},
                ‖(if h : k.down.1 = N then v.down (h ▸ k.down.2) else (0 : ℂ))‖ ≤ ‖v‖ := fun k => by
              split_ifs with h
              · exact norm_le_pi_norm v.down (h ▸ k.down.2)
              · simp
            calc dist _ _ ≤ ‖_‖ + ‖_‖ := dist_le_norm_add_norm _ _
              _ ≤ ‖v‖ + ‖v‖ := add_le_add (hbound i) (hbound j)
              _ = 2 * ‖v‖ := (two_mul _).symm)
      map_add' := fun v₁ v₂ => by
        ext i
        change (if h : i.down.1 = N then (v₁ + v₂).down (h ▸ i.down.2) else (0 : ℂ)) =
          (if h : i.down.1 = N then v₁.down (h ▸ i.down.2) else (0 : ℂ)) +
          (if h : i.down.1 = N then v₂.down (h ▸ i.down.2) else (0 : ℂ))
        split_ifs <;> simp
      map_smul' := fun c v => by
        ext i
        change (if h : i.down.1 = N then (c • v).down (h ▸ i.down.2) else (0 : ℂ)) =
          c * (if h : i.down.1 = N then v.down (h ▸ i.down.2) else (0 : ℂ))
        split_ifs <;> simp }
    1 fun v => by
      rw [one_mul, BoundedContinuousFunction.norm_le (norm_nonneg v)]
      intro i
      change ‖(if h : i.down.1 = N then v.down (h ▸ i.down.2) else (0 : ℂ))‖ ≤ ‖v‖
      split_ifs with h
      · exact norm_le_pi_norm v.down (h ▸ i.down.2)
      · simp

lemma evalBlock_singleBlock_same (N : ℕ) (v : RadY.{u} (N + 1)) :
    evalBlock.{u} N (singleBlock.{u} N v) = v := by
  ext ε
  change (if h : N = N then v.down (h ▸ ε) else 0) = v.down ε
  simp

lemma evalBlock_singleBlock_ne {N k : ℕ} (hk : k ≠ N) (v : RadY.{u} (N + 1)) :
    evalBlock.{u} k (singleBlock.{u} N v) = 0 := by
  ext ε
  change (if h : k = N then v.down (h ▸ ε) else 0) = 0
  simp [hk]

lemma norm_singleBlock_le (N : ℕ) : ‖singleBlock.{u} N‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

lemma forward_obstruction {S : Type u} [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S]
    (μ : Measure S) [IsFiniteMeasure μ]
    (χ : C₀(S, ℂ) → ℂ)
    (hχ_add : ∀ a b, χ (a + b) = χ a + χ b)
    (hχ_smul : ∀ (c : ℂ) a, χ (c • a) = c * χ a)
    (hχ_mul : ∀ a b, χ (a * b) = χ a * χ b)
    (hχ_norm : ∀ a, ‖χ a‖ ≤ ‖a‖)
    (hflat : IsStrictlyFlat (c0LinftyAction μ))
    (hsep : ∀ n : ℕ, ∃ (E : Fin n → Set S) (hEm : ∀ j, MeasurableSet (E j))
      (_ : Pairwise (fun i j => Disjoint (E i) (E j)))
      (φ : Fin n → StrongDual ℂ (Lp ℂ ∞ μ)),
      (∀ j, ‖φ j‖ ≤ 1) ∧
      (∀ i j, φ i (indLp μ (hEm j)) = if i = j then 1 else 0) ∧
      (∀ i f z, φ i (c0LinftyAction μ f z) = χ f * φ i z)) :
    False := by
  let actY : AllRadY.{u} → C₀(S, ℂ) → AllRadY.{u} := fun y a => χ a • y
  let actX : AllRadX.{u} → C₀(S, ℂ) → AllRadX.{u} := fun x a => χ a • x
  have hactY : IsRightBanachModule actY := by
    refine ⟨fun x y a => smul_add _ _ _, fun x a b => by dsimp only [actY]; rw [hχ_add, add_smul],
      fun c x a => by dsimp only [actY]; rw [smul_comm],
      fun c x a => by dsimp only [actY]; rw [hχ_smul, mul_smul],
      fun x a b => by dsimp only [actY]; rw [hχ_mul, mul_comm, mul_smul], fun x a => ?_⟩
    dsimp only [actY]
    rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_left (hχ_norm a) (norm_nonneg x)
  have hactX : IsRightBanachModule actX := by
    refine ⟨fun x y a => smul_add _ _ _, fun x a b => by dsimp only [actX]; rw [hχ_add, add_smul],
      fun c x a => by dsimp only [actX]; rw [smul_comm],
      fun c x a => by dsimp only [actX]; rw [hχ_smul, mul_smul],
      fun x a b => by dsimp only [actX]; rw [hχ_mul, mul_comm, mul_smul], fun x a => ?_⟩
    dsimp only [actX]
    rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_left (hχ_norm a) (norm_nonneg x)
  let ξ : AllRadX.{u} →L[ℂ] AllRadY.{u} := allRadXSubmodule.{u}.subtypeL
  have hξ_mor : IsRightModuleMorphism actX actY ξ := fun x a => rfl
  have hξ_iso : Isometry ξ := isometry_subtype_coe
  obtain ⟨op, c, hop_tmul, hc_pos, hop_low⟩ :=
    hflat AllRadX.{u} actX hactX AllRadY.{u} actY hactY ξ hξ_mor hξ_iso
      (ModTensorSpace actX (c0LinftyAction μ)) (modTensorIncl actX (c0LinftyAction μ))
      (isModuleProjectiveTensor_modTensorSpace actX (c0LinftyAction μ))
      (ModTensorSpace actY (c0LinftyAction μ)) (modTensorIncl actY (c0LinftyAction μ))
      (isModuleProjectiveTensor_modTensorSpace actY (c0LinftyAction μ))
  obtain ⟨N, hN⟩ := exists_nat_gt (24 / c ^ 2)
  let m : ℕ := N + 1
  rcases hsep m with ⟨E, hEm, hEd, φ, hφn, hφ_ind, hφ_act⟩
  let singleY : RadY.{u} m →L[ℂ] AllRadY.{u} := singleBlock.{u} N
  have hsingleY_norm : ‖singleY‖ ≤ 1 := norm_singleBlock_le N
  have hsingleX_mem : ∀ (j : Fin m), singleY (radVec.{u} m j) ∈ allRadXSubmodule.{u} := by
    intro j k
    by_cases hk : k = N
    · subst hk
      rw [evalBlock_singleBlock_same]
      exact Submodule.subset_span ⟨j, rfl⟩
    · rw [evalBlock_singleBlock_ne hk]
      exact Submodule.zero_mem _
  let xj : Fin m → AllRadX.{u} := fun j => ⟨singleY (radVec.{u} m j), hsingleX_mem j⟩
  let t : TensorProduct ℂ AllRadX.{u} (Lp ℂ ∞ μ) :=
    ∑ j : Fin m, TensorProduct.tmul ℂ (xj j) (indLp μ (hEm j))
  -- Lower bound on ‖modTensorIncl actX ... t‖
  let B : AllRadX.{u} →ₗ[ℂ] Lp ℂ ∞ μ →ₗ[ℂ] ℂ :=
    LinearMap.mk₂ ℂ (fun x z => ∑ j : Fin m, radCoord.{u} m j (evalBlock.{u} N x.1) * φ j z)
      (fun x₁ x₂ z => by
        simp only [Submodule.coe_add, map_add, add_mul, Finset.sum_add_distrib])
      (fun a x z => by
        simp only [SetLike.val_smul, map_smul, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring)
      (fun x z₁ z₂ => by simp only [map_add, mul_add, Finset.sum_add_distrib])
      (fun a x z => by
        simp only [map_smul, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring)
  have hB_bound : ∀ x z, ‖B x z‖ ≤ 2 * ‖x‖ * ‖z‖ := by
    intro x z
    change ‖∑ j : Fin m, radCoord.{u} m j (evalBlock.{u} N x.1) * φ j z‖ ≤ 2 * ‖x‖ * ‖z‖
    calc ‖∑ j : Fin m, radCoord.{u} m j (evalBlock.{u} N x.1) * φ j z‖
      _ ≤ ∑ j : Fin m, ‖radCoord.{u} m j (evalBlock.{u} N x.1) * φ j z‖ := norm_sum_le _ _
      _ ≤ ∑ j : Fin m, ‖radCoord.{u} m j (evalBlock.{u} N x.1)‖ * ‖z‖ := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [norm_mul]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        calc ‖φ j z‖ ≤ ‖φ j‖ * ‖z‖ := (φ j).le_opNorm z
          _ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right (hφn j) (norm_nonneg _)
          _ = ‖z‖ := one_mul _
      _ = (∑ j : Fin m, ‖radCoord.{u} m j (evalBlock.{u} N x.1)‖) * ‖z‖ := (Finset.sum_mul _ _ _).symm
      _ ≤ (2 * ‖evalBlock.{u} N x.1‖) * ‖z‖ :=
        mul_le_mul_of_nonneg_right (sum_norm_radCoord_le (x.2 N)) (norm_nonneg _)
      _ ≤ (2 * ‖x‖) * ‖z‖ := by
        gcongr
        exact norm_evalBlock_le N x.1
  have hB_bal : ∀ x a z, B (actX x a) z = B x (c0LinftyAction μ a z) := by
    intro x a z
    change (∑ j : Fin m, radCoord.{u} m j (evalBlock.{u} N (χ a • x).1) * φ j z) =
      ∑ j : Fin m, radCoord.{u} m j (evalBlock.{u} N x.1) * φ j (c0LinftyAction μ a z)
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [SetLike.val_smul, map_smul, smul_eq_mul, hφ_act]
    ring
  have hB_t : TensorProduct.lift B t = (m : ℂ) := by
    dsimp only [t]
    rw [map_sum]
    have hterm : ∀ j : Fin m, TensorProduct.lift B (TensorProduct.tmul ℂ (xj j) (indLp μ (hEm j))) = 1 := by
      intro j
      rw [TensorProduct.lift.tmul]
      change ∑ i : Fin m, radCoord.{u} m i (evalBlock.{u} N (xj j).1) * φ i (indLp μ (hEm j)) = 1
      have hcoord : ∀ i : Fin m, radCoord.{u} m i (evalBlock.{u} N (xj j).1) = if i = j then 1 else 0 := fun i => by
        change radCoord.{u} m i (evalBlock.{u} N (singleBlock.{u} N (radVec.{u} m j))) = _
        rw [evalBlock_singleBlock_same, radCoord_radVec]
      simp_rw [hcoord, hφ_ind]
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [hij]
      · intro h; exact absurd (Finset.mem_univ j) h
    simp [hterm]
  have hlow_t : (m : ℝ) / 2 ≤ ‖modTensorIncl actX (c0LinftyAction μ) t‖ := by
    have h := norm_lift_le_modProjTensorNorm actX (c0LinftyAction μ) B (by norm_num) hB_bound hB_bal t
    rw [hB_t, Complex.norm_natCast] at h
    rw [(isModuleProjectiveTensor_modTensorSpace actX (c0LinftyAction μ)).2.2 t]
    linarith
  -- Upper bound on ‖op (modTensorIncl actX ... t)‖
  let Ψ₀ : LinfFin.{u} m →ₗ[ℂ] Lp ℂ ∞ μ :=
    { toFun := fun w => ∑ j : Fin m, w.down j • indLp μ (hEm j)
      map_add' := fun w₁ w₂ => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun a w => by
        simp only [Finset.smul_sum, ULift.smul_down, Pi.smul_apply, smul_eq_mul, mul_smul,
          RingHom.id_apply] }
  let Ψ : LinfFin.{u} m →L[ℂ] Lp ℂ ∞ μ :=
    Ψ₀.mkContinuous 1 fun w => by
      rw [one_mul]
      exact norm_sum_indLp_le hEm hEd w.down
  have hΨ_norm : ‖Ψ‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  have hop_t : op (modTensorIncl actX (c0LinftyAction μ) t) =
      modTensorIncl actY (c0LinftyAction μ)
        (TensorProduct.map singleY.toLinearMap Ψ.toLinearMap
          (∑ j : Fin m, TensorProduct.tmul ℂ (radVec.{u} m j) (linfBasis.{u} m j))) := by
    dsimp only [t]
    rw [map_sum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hop_tmul]
    congr 1
    simp only [TensorProduct.map_tmul, ContinuousLinearMap.coe_coe]
    have hΨ_b : Ψ (linfBasis.{u} m j) = indLp μ (hEm j) := by
      change ∑ i : Fin m, (Pi.single (M := fun _ => ℂ) j (1 : ℂ) i) • indLp μ (hEm i) = indLp μ (hEm j)
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [hij]
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [hΨ_b]
    rfl
  have hup_t : ‖op (modTensorIncl actX (c0LinftyAction μ) t)‖ ≤ Real.sqrt (6 * (m : ℝ)) := by
    rw [hop_t, (isModuleProjectiveTensor_modTensorSpace actY (c0LinftyAction μ)).2.2]
    calc modProjTensorNorm actY (c0LinftyAction μ) _
      _ ≤ projCrossNorm AllRadY.{u} (Lp ℂ ∞ μ) _ := modProjTensorNorm_le_projCrossNorm _ _ _
      _ ≤ ‖singleY‖ * ‖Ψ‖ * projCrossNorm (RadY.{u} m) (LinfFin.{u} m)
          (∑ j : Fin m, TensorProduct.tmul ℂ (radVec.{u} m j) (linfBasis.{u} m j)) :=
        projCrossNorm_map_le singleY Ψ _
      _ ≤ 1 * 1 * Real.sqrt (6 * (m : ℝ)) := by
        refine mul_le_mul (mul_le_mul hsingleY_norm hΨ_norm (norm_nonneg _) zero_le_one)
          (projCrossNorm_rademacher_le m) (projCrossNorm_nonneg _) (by positivity)
      _ = Real.sqrt (6 * (m : ℝ)) := by ring
  have hcomb : c * ((m : ℝ) / 2) ≤ Real.sqrt (6 * (m : ℝ)) :=
    (mul_le_mul_of_nonneg_left hlow_t hc_pos.le).trans
      ((hop_low (modTensorIncl actX (c0LinftyAction μ) t)).trans hup_t)
  have hm_pos : (0 : ℝ) < m := by positivity
  have hsq : (c * ((m : ℝ) / 2)) ^ 2 ≤ 6 * (m : ℝ) := by
    calc (c * ((m : ℝ) / 2)) ^ 2
      _ ≤ (Real.sqrt (6 * (m : ℝ))) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hcomb 2
      _ = 6 * (m : ℝ) := Real.sq_sqrt (by positivity)
  have hm_gt : 24 / c ^ 2 < (m : ℝ) := by
    dsimp only [m]; push_cast; linarith
  have hmul_gt : 24 < c ^ 2 * (m : ℝ) := by
    rwa [div_lt_iff₀ (sq_pos_of_pos hc_pos), mul_comm] at hm_gt
  have h1 : (c * ((m : ℝ) / 2)) ^ 2 = (c ^ 2 * (m : ℝ)) * (m : ℝ) / 4 := by ring
  rw [h1] at hsq
  have h2 : 24 * (m : ℝ) < (c ^ 2 * (m : ℝ)) * (m : ℝ) := mul_lt_mul_of_pos_right hmul_gt hm_pos
  linarith

theorem forward_direction {S : Type u} [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S]
    (μ : Measure S) [IsFiniteMeasure μ]
    (hflat : IsStrictlyFlat (c0LinftyAction μ)) :
    (∀ s : S, essentialMultiplicity μ s < ⊤) ∧ essentialMultiplicityAtInfty μ < ⊤ := by
  constructor
  · intro s
    rw [lt_top_iff_ne_top]
    intro htop
    refine forward_obstruction μ (fun f => f s) (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ => rfl) (fun f => by simpa [ZeroAtInftyContinuousMap.norm_toBCF_eq_norm] using f.toBCF.norm_coe_le_norm s)
      hflat fun n => ?_
    rcases hasMultiplicityAtLeast_of_essentialMultiplicity_eq_top htop n with ⟨E, hEm, hEd, hEp⟩
    have hex : ∀ j : Fin n, ∃ φ : StrongDual ℂ (Lp ℂ ∞ μ),
        ‖φ‖ ≤ 1 ∧ φ (indLp μ (hEm j)) = 1 ∧
        (∀ (E' : Set S) (hE' : MeasurableSet E'), Disjoint (E j) E' → φ (indLp μ hE') = 0) ∧
        (∀ f z, φ (c0LinftyAction μ f z) = f s * φ z) := fun j =>
      exists_sep_functional_at_pt (hEm j) (hEp j)
    choose φ hφn hφ1 hφ0 hφa using hex
    refine ⟨E, hEm, hEd, φ, hφn, fun i j => ?_, hφa⟩
    by_cases hij : i = j
    · subst hij; simp [hφ1 i]
    · simp [hij, hφ0 i (E j) (hEm j) (hEd hij)]
  · rw [lt_top_iff_ne_top]
    intro htop
    refine forward_obstruction μ (fun _ => 0) (fun _ _ => by simp) (fun _ _ => by simp)
      (fun _ _ => by simp) (fun _ => by simp) hflat fun n => ?_
    rcases hasInftyMultiplicityAtLeast_of_eq_top htop n with ⟨E, hEm, hEd, hEp⟩
    have hex : ∀ j : Fin n, ∃ φ : StrongDual ℂ (Lp ℂ ∞ μ),
        ‖φ‖ ≤ 1 ∧ φ (indLp μ (hEm j)) = 1 ∧
        (∀ (E' : Set S) (hE' : MeasurableSet E'), Disjoint (E j) E' → φ (indLp μ hE') = 0) ∧
        (∀ f z, φ (c0LinftyAction μ f z) = 0) := fun j =>
      exists_sep_functional_at_infty (hEm j) (hEp j)
    choose φ hφn hφ1 hφ0 hφa using hex
    refine ⟨E, hEm, hEd, φ, hφn, fun i j => ?_, fun i f z => by simp [hφa]⟩
    by_cases hij : i = j
    · subst hij; simp [hφ1 i]
    · simp [hij, hφ0 i (E j) (hEm j) (hEd hij)]

end StrictFlatnessObstruction

end ForwardDirection

section UniformMultiplicityBound

lemma exists_infinite_nhds_of_infinite_compact {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {T : Set X} (hT : T.Infinite) :
    ∃ p : X, ∀ U : Set X, IsOpen U → p ∈ U → (U ∩ T).Infinite := by
  by_contra h
  push Not at h
  choose U hUopen hpU hUfin using h
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hUopen (fun x _ => Set.mem_iUnion.mpr ⟨x, hpU x⟩)
  have hsub : T ⊆ ⋃ x ∈ t, (U x ∩ T) := by
    intro y hy
    rcases Set.mem_iUnion₂.mp (ht (Set.mem_univ y)) with ⟨x, hx, hyU⟩
    exact Set.mem_iUnion₂.mpr ⟨x, hx, hyU, hy⟩
  have hfin : (⋃ x ∈ t, (U x ∩ T)).Finite := t.finite_toSet.biUnion fun x _ => hUfin x
  exact hT (hfin.subset hsub)

lemma hasMultiplicityAtLeast_of_lt_essentialMultiplicity
    {S : Type u} [TopologicalSpace S] [MeasurableSpace S] {μ : Measure S} {s : S} {n : ℕ}
    (h : (n : ℕ∞) < essentialMultiplicity μ s) : HasMultiplicityAtLeast μ s n := by
  unfold essentialMultiplicity at h
  rcases lt_sSup_iff.mp h with ⟨m, ⟨k, rfl, hk⟩, hlt⟩
  have hnk : n ≤ k := Nat.le_of_lt (by exact_mod_cast hlt)
  exact hasMultiplicityAtLeast_mono hnk hk

lemma exists_uniform_multiplicity_bound
    {S : Type u} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
    [MeasurableSpace S] [BorelSpace S] (μ : Measure S)
    (hS : ∀ s : S, essentialMultiplicity μ s < ⊤)
    (hInf : essentialMultiplicityAtInfty μ < ⊤) :
    ∃ N : ℕ, 1 ≤ N ∧ (∀ s : S, essentialMultiplicity μ s ≤ N) ∧
      essentialMultiplicityAtInfty μ ≤ N := by
  have hbddS : ∃ N₁ : ℕ, ∀ s : S, essentialMultiplicity μ s ≤ N₁ := by
    by_contra hunb
    push Not at hunb
    have hstep : ∀ (k : ℕ) (prev : Fin k → S),
        ∃ s : S, HasMultiplicityAtLeast μ s k ∧ ∀ i : Fin k, s ≠ prev i := by
      intro k prev
      have hfin : ∀ i : Fin k, ∃ m : ℕ, essentialMultiplicity μ (prev i) = m := fun i =>
        WithTop.ne_top_iff_exists.mp (hS (prev i)).ne |>.imp fun _ hm => hm.symm
      choose m hm using hfin
      let M : ℕ := max k (Finset.univ.sup m + 1)
      rcases hunb M with ⟨s, hs⟩
      refine ⟨s, hasMultiplicityAtLeast_mono (le_max_left _ _)
        (hasMultiplicityAtLeast_of_lt_essentialMultiplicity hs), fun i heq => ?_⟩
      subst heq
      rw [hm i] at hs
      have hle : m i ≤ M := le_trans (Finset.le_sup (Finset.mem_univ i))
        (le_trans (Nat.le_succ _) (le_max_right _ _))
      exact not_lt_of_ge (by exact_mod_cast hle : (m i : ℕ∞) ≤ M) hs
    let buildSeq : (k : ℕ) →
        { f : Fin k → S // (∀ i : Fin k, HasMultiplicityAtLeast μ (f i) i.1) ∧ Function.Injective f } :=
      Nat.rec ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩ fun k prev =>
        let s := (hstep k prev.1).choose
        let hs := (hstep k prev.1).choose_spec
        ⟨Fin.snoc (α := fun _ => S) prev.1 s,
          fun i => by
            refine Fin.lastCases ?_ (fun j => ?_) i
            · simpa using hs.1
            · simpa using prev.2.1 j,
          fun i j => by
            refine Fin.lastCases ?_ (fun i' => ?_) i
            · refine Fin.lastCases (fun _ => rfl) (fun j' h => ?_) j
              simp only [Fin.snoc_last, Fin.snoc_castSucc] at h
              exact absurd h (hs.2 j')
            · refine Fin.lastCases (fun h => ?_) (fun j' h => ?_) j
              · simp only [Fin.snoc_last, Fin.snoc_castSucc] at h
                exact absurd h.symm (hs.2 i')
              · simp only [Fin.snoc_castSucc] at h
                exact congrArg Fin.castSucc (prev.2.2 h)⟩
    let t : ℕ → S := fun k => (buildSeq (k + 1)).1 (Fin.last k)
    have ht_mult : ∀ k : ℕ, HasMultiplicityAtLeast μ (t k) k := fun k =>
      (buildSeq (k + 1)).2.1 (Fin.last k)
    have ht_prefix : ∀ {a b : ℕ} (hab : a ≤ b) (i : Fin a),
        (buildSeq b).1 (Fin.castLE hab i) = (buildSeq a).1 i := by
      intro a b hab
      induction hab with
      | refl => intro i; rfl
      | @step m hma ih =>
        intro i
        have hstep_eq : (buildSeq (m + 1)).1 (Fin.castLE (Nat.le_succ_of_le hma) i) =
            (buildSeq m).1 (Fin.castLE hma i) := by
          have hcast : Fin.castLE (Nat.le_succ_of_le hma) i = (Fin.castLE hma i).castSucc := rfl
          rw [hcast]
          exact Fin.snoc_castSucc (α := fun _ => S) _ (buildSeq m).1 (Fin.castLE hma i)
        exact hstep_eq.trans (ih i)
    have ht_inj : Function.Injective t := by
      intro a b hab
      wlog hle : a ≤ b generalizing a b
      · exact (this hab.symm (le_of_not_ge hle)).symm
      have h1 : (buildSeq (b + 1)).1 (Fin.castLE (Nat.succ_le_succ hle) (Fin.last a)) = t a :=
        ht_prefix (Nat.succ_le_succ hle) (Fin.last a)
      have h2 : Fin.castLE (Nat.succ_le_succ hle) (Fin.last a) = Fin.last b :=
        (buildSeq (b + 1)).2.2 (h1.trans hab)
      have h3 := congrArg Fin.val h2
      simpa using h3
    let T : Set (OnePoint S) := Set.range (fun k : ℕ => (t k : OnePoint S))
    have hT_inf : T.Infinite := Set.infinite_range_of_injective (OnePoint.coe_injective.comp ht_inj)
    obtain ⟨p, hp⟩ := exists_infinite_nhds_of_infinite_compact hT_inf
    have hstepG : ∀ (k : ℕ) (G : Set (OnePoint S)), IsOpen G → p ∈ G →
        ∃ (m : ℕ) (W : Set S) (G' : Set (OnePoint S)),
          k ≤ m ∧ IsOpen W ∧ t m ∈ W ∧ ((↑) '' W : Set (OnePoint S)) ⊆ G ∧
          IsOpen G' ∧ p ∈ G' ∧ G' ⊆ G ∧ Disjoint ((↑) '' W : Set (OnePoint S)) G' := by
      intro k G hG hpG
      have hinf : (G ∩ T).Infinite := hp G hG hpG
      let bad : Set (OnePoint S) := insert p ((fun i : Fin k => (t i.1 : OnePoint S)) '' Set.univ)
      have hbad_fin : bad.Finite := (Set.finite_univ.image _).insert p
      have hdiff_nonempty : ((G ∩ T) \ bad).Nonempty := (hinf.sdiff hbad_fin).nonempty
      rcases hdiff_nonempty with ⟨y, ⟨hyG, m, rfl⟩, hybad⟩
      have hne_p : (t m : OnePoint S) ≠ p := fun h => hybad (Set.mem_insert_iff.mpr (Or.inl h))
      have hkm : k ≤ m := by
        by_contra hlt
        have hlt' : m < k := Nat.lt_of_not_ge hlt
        exact hybad (Set.mem_insert_iff.mpr (Or.inr ⟨⟨m, hlt'⟩, Set.mem_univ _, rfl⟩))
      obtain ⟨U, V, hUopen, hVopen, htmU, hpV, hUV⟩ := t2_separation hne_p
      refine ⟨m, ((↑) : S → OnePoint S) ⁻¹' (U ∩ G), V ∩ G, hkm,
        (hUopen.inter hG).preimage OnePoint.continuous_coe, ⟨htmU, hyG⟩, ?_,
        hVopen.inter hG, ⟨hpV, hpG⟩, Set.inter_subset_right, ?_⟩
      · rintro _ ⟨x, hx, rfl⟩
        exact hx.2
      · rw [Set.disjoint_left]
        rintro _ ⟨x, hx, rfl⟩ hxVG
        exact Set.disjoint_left.mp hUV hx.1 hxVG.1
    let extractStep : ℕ → { G : Set (OnePoint S) // IsOpen G ∧ p ∈ G } :=
      Nat.rec ⟨Set.univ, isOpen_univ, Set.mem_univ p⟩ fun k prev =>
        let h := hstepG k prev.1 prev.2.1 prev.2.2
        ⟨h.choose_spec.choose_spec.choose,
          h.choose_spec.choose_spec.choose_spec.2.2.2.2.1,
          h.choose_spec.choose_spec.choose_spec.2.2.2.2.2.1⟩
    let mSeq : ℕ → ℕ := fun k => (hstepG k (extractStep k).1 (extractStep k).2.1 (extractStep k).2.2).choose
    let WSeq : ℕ → Set S := fun k =>
      (hstepG k (extractStep k).1 (extractStep k).2.1 (extractStep k).2.2).choose_spec.choose
    have hSpec : ∀ k : ℕ,
        k ≤ mSeq k ∧ IsOpen (WSeq k) ∧ t (mSeq k) ∈ WSeq k ∧
        ((↑) '' WSeq k : Set (OnePoint S)) ⊆ (extractStep k).1 ∧
        (extractStep (k + 1)).1 ⊆ (extractStep k).1 ∧
        Disjoint ((↑) '' WSeq k : Set (OnePoint S)) (extractStep (k + 1)).1 := by
      intro k
      have hs := (hstepG k (extractStep k).1 (extractStep k).2.1 (extractStep k).2.2).choose_spec.choose_spec.choose_spec
      exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2⟩
    have hG_anti : Antitone (fun k => (extractStep k).1) :=
      antitone_nat_of_succ_le fun k => (hSpec k).2.2.2.2.1
    have hW_disj : Pairwise (fun i j => Disjoint (WSeq i) (WSeq j)) := by
      intro i j hij
      wlog hlt : i < j generalizing i j
      · exact (this hij.symm (lt_of_le_of_ne (le_of_not_gt hlt) hij.symm)).symm
      rw [Set.disjoint_left]
      intro x hxi hxj
      have h1 : (x : OnePoint S) ∈ (↑) '' WSeq i := ⟨x, hxi, rfl⟩
      have h2 : (x : OnePoint S) ∈ (extractStep (i + 1)).1 :=
        hG_anti (Nat.succ_le_of_lt hlt) ((hSpec j).2.2.2.1 ⟨x, hxj, rfl⟩)
      exact Set.disjoint_left.mp (hSpec i).2.2.2.2.2 h1 h2
    let sSeq : ℕ → S := fun k => t (mSeq k)
    have hs_mult : ∀ k : ℕ, HasMultiplicityAtLeast μ (sSeq k) k := fun k =>
      hasMultiplicityAtLeast_mono (hSpec k).1 (ht_mult (mSeq k))
    choose FSeq hFmeas hFdisj hFpos using hs_mult
    let E : ℕ → Set S := fun j => ⋃ (k : ℕ) (h : j < k), FSeq k ⟨j, h⟩ ∩ WSeq k
    have hEmeas : ∀ j : ℕ, MeasurableSet (E j) := fun j =>
      MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun h =>
        (hFmeas k ⟨j, h⟩).inter (hSpec k).2.1.measurableSet
    have hEdisj : Pairwise (fun i j => Disjoint (E i) (E j)) := by
      intro i j hij
      rw [Set.disjoint_left]
      intro x hxi hxj
      rcases Set.mem_iUnion.mp hxi with ⟨k₁, hxi⟩
      rcases Set.mem_iUnion.mp hxi with ⟨hik₁, hxF1, hxW1⟩
      rcases Set.mem_iUnion.mp hxj with ⟨k₂, hxj⟩
      rcases Set.mem_iUnion.mp hxj with ⟨hjk₂, hxF2, hxW2⟩
      by_cases hk : k₁ = k₂
      · subst hk
        have hne : (⟨i, hik₁⟩ : Fin k₁) ≠ ⟨j, hjk₂⟩ := fun h => hij (congrArg Fin.val h)
        exact Set.disjoint_left.mp (hFdisj k₁ hne) hxF1 hxF2
      · exact Set.disjoint_left.mp (hW_disj hk) hxW1 hxW2
    have hs_inj : Function.Injective sSeq := by
      intro i j hij
      by_contra hne
      have h1 : sSeq i ∈ WSeq i := (hSpec i).2.2.1
      have h2 : sSeq i ∈ WSeq j := hij ▸ (hSpec j).2.2.1
      exact Set.disjoint_left.mp (hW_disj hne) h1 h2
    let T' : Set (OnePoint S) := Set.range (fun k : ℕ => (sSeq k : OnePoint S))
    have hT'_inf : T'.Infinite := Set.infinite_range_of_injective (OnePoint.coe_injective.comp hs_inj)
    obtain ⟨q, hq⟩ := exists_infinite_nhds_of_infinite_compact hT'_inf
    cases q with
    | infty =>
      have htop : ∀ N : ℕ, HasInftyMultiplicityAtLeast μ N := by
        intro N
        refine ⟨fun j => E j.1, fun j => hEmeas j.1,
          fun i j hij => hEdisj (Fin.val_ne_of_ne hij), fun j L hLc => ?_⟩
        let U : Set (OnePoint S) := ((↑) '' L)ᶜ
        have hUopen : IsOpen U :=
          OnePoint.isOpen_compl_image_coe.mpr ⟨hLc.isClosed, hLc⟩
        have hinfU : (OnePoint.infty : OnePoint S) ∈ U := OnePoint.infty_notMem_image_coe
        have hinf_set : (U ∩ T').Infinite := hq U hUopen hinfU
        let bad : Set (OnePoint S) := (fun k : Fin (j.1 + 1) => (sSeq k.1 : OnePoint S)) '' Set.univ
        have hbad_fin : bad.Finite := Set.finite_univ.image _
        rcases (hinf_set.sdiff hbad_fin).nonempty with ⟨y, ⟨hyU, k, rfl⟩, hybad⟩
        have hjk : j.1 < k := by
          by_contra hle
          have hlt : k < j.1 + 1 := Nat.lt_succ_of_le (le_of_not_gt hle)
          exact hybad ⟨⟨k, hlt⟩, Set.mem_univ _, rfl⟩
        have hsL : sSeq k ∈ Lᶜ := fun hsL => hyU ⟨sSeq k, hsL, rfl⟩
        have hsub : FSeq k ⟨j.1, hjk⟩ ∩ (WSeq k ∩ Lᶜ) ⊆ E j.1 \ L := by
          intro x ⟨hxF, hxW, hxL⟩
          exact ⟨Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨hjk, hxF, hxW⟩⟩, hxL⟩
        have hposk : 0 < μ (FSeq k ⟨j.1, hjk⟩ ∩ (WSeq k ∩ Lᶜ)) :=
          hFpos k ⟨j.1, hjk⟩ (WSeq k ∩ Lᶜ) ((hSpec k).2.1.inter hLc.isClosed.isOpen_compl)
            ⟨(hSpec k).2.2.1, hsL⟩
        exact lt_of_lt_of_le hposk (measure_mono hsub)
      have heq_top : essentialMultiplicityAtInfty μ = ⊤ := by
        by_contra hne
        rcases WithTop.ne_top_iff_exists.mp hne with ⟨M, hM⟩
        have hle : ((M + 1 : ℕ) : ℕ∞) ≤ essentialMultiplicityAtInfty μ :=
          le_sSup ⟨M + 1, rfl, htop (M + 1)⟩
        rw [← hM] at hle
        exact absurd (Nat.cast_le.mp hle) (Nat.not_succ_le_self M)
      exact hInf.ne heq_top
    | coe s₀ =>
      have htop : ∀ N : ℕ, HasMultiplicityAtLeast μ s₀ N := by
        intro N
        refine ⟨fun j => E j.1, fun j => hEmeas j.1,
          fun i j hij => hEdisj (Fin.val_ne_of_ne hij), fun j U hUopen hs₀U => ?_⟩
        let U' : Set (OnePoint S) := (↑) '' U
        have hU'open : IsOpen U' := OnePoint.isOpen_image_coe.mpr hUopen
        have hs₀U' : (s₀ : OnePoint S) ∈ U' := ⟨s₀, hs₀U, rfl⟩
        have hinf_set : (U' ∩ T').Infinite := hq U' hU'open hs₀U'
        let bad : Set (OnePoint S) := (fun k : Fin (j.1 + 1) => (sSeq k.1 : OnePoint S)) '' Set.univ
        have hbad_fin : bad.Finite := Set.finite_univ.image _
        rcases (hinf_set.sdiff hbad_fin).nonempty with ⟨y, ⟨hyU', k, rfl⟩, hybad⟩
        have hjk : j.1 < k := by
          by_contra hle
          have hlt : k < j.1 + 1 := Nat.lt_succ_of_le (le_of_not_gt hle)
          exact hybad ⟨⟨k, hlt⟩, Set.mem_univ _, rfl⟩
        have hskU : sSeq k ∈ U := by
          rcases hyU' with ⟨x, hxU, hxe⟩
          exact OnePoint.coe_injective hxe ▸ hxU
        have hsub : FSeq k ⟨j.1, hjk⟩ ∩ (WSeq k ∩ U) ⊆ E j.1 ∩ U := by
          intro x ⟨hxF, hxW, hxU⟩
          exact ⟨Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨hjk, hxF, hxW⟩⟩, hxU⟩
        have hposk : 0 < μ (FSeq k ⟨j.1, hjk⟩ ∩ (WSeq k ∩ U)) :=
          hFpos k ⟨j.1, hjk⟩ (WSeq k ∩ U) ((hSpec k).2.1.inter hUopen) ⟨(hSpec k).2.2.1, hskU⟩
        exact lt_of_lt_of_le hposk (measure_mono hsub)
      have heq_top : essentialMultiplicity μ s₀ = ⊤ := by
        by_contra hne
        rcases WithTop.ne_top_iff_exists.mp hne with ⟨M, hM⟩
        have hle : ((M + 1 : ℕ) : ℕ∞) ≤ essentialMultiplicity μ s₀ :=
          le_sSup ⟨M + 1, rfl, htop (M + 1)⟩
        rw [← hM] at hle
        exact absurd (Nat.cast_le.mp hle) (Nat.not_succ_le_self M)
      exact (hS s₀).ne heq_top
  rcases hbddS with ⟨N₁, hN₁⟩
  rcases WithTop.ne_top_iff_exists.mp hInf.ne with ⟨N₂, hN₂⟩
  refine ⟨max (max N₁ N₂) 1, le_max_right _ _, fun s => ?_, ?_⟩
  · exact (hN₁ s).trans (Nat.cast_le.mpr (le_trans (le_max_left N₁ N₂) (le_max_left _ 1)))
  · rw [← hN₂]
    exact Nat.cast_le.mpr (le_trans (le_max_right N₁ N₂) (le_max_left _ 1))

end UniformMultiplicityBound

section LinftyCStarAndGelfand

variable {S : Type u} [MeasurableSpace S]

/-- Wrapper giving `Lp ℂ ∞ μ` its commutative unital C*-algebra structure without typeclass clashes. -/
structure LinftyAlg (μ : Measure S) where
  val : Lp ℂ ∞ μ

namespace LinftyAlg

variable {μ : Measure S}

lemma ext {a b : LinftyAlg μ} (h : a.val = b.val) : a = b := by
  cases a; cases b; congr

noncomputable instance : Zero (LinftyAlg μ) := ⟨⟨0⟩⟩
noncomputable instance : Add (LinftyAlg μ) := ⟨fun a b => ⟨a.val + b.val⟩⟩
noncomputable instance : Neg (LinftyAlg μ) := ⟨fun a => ⟨-a.val⟩⟩
noncomputable instance : Sub (LinftyAlg μ) := ⟨fun a b => ⟨a.val - b.val⟩⟩
noncomputable instance : SMul ℕ (LinftyAlg μ) := ⟨fun n a => ⟨n • a.val⟩⟩
noncomputable instance : SMul ℤ (LinftyAlg μ) := ⟨fun n a => ⟨n • a.val⟩⟩
noncomputable instance : SMul ℂ (LinftyAlg μ) := ⟨fun c a => ⟨c • a.val⟩⟩
noncomputable instance : One (LinftyAlg μ) :=
  ⟨⟨(memLp_top_const (1 : ℂ)).toLp (fun _ => (1 : ℂ))⟩⟩
noncomputable instance : Mul (LinftyAlg μ) := ⟨fun a b => ⟨a.val • b.val⟩⟩

lemma star_memLp (a : LinftyAlg μ) : MemLp (fun x => star (a.val x)) ∞ μ := by
  refine ⟨continuous_star.comp_aestronglyMeasurable (Lp.aestronglyMeasurable a.val), ?_⟩
  have hle : eLpNorm (fun x => star (a.val x)) ∞ μ ≤ eLpNorm (a.val : S → ℂ) ∞ μ := by
    refine eLpNorm_mono_enorm fun x => ?_
    simp
  exact lt_of_le_of_lt hle (Lp.eLpNorm_lt_top a.val)

noncomputable instance : Star (LinftyAlg μ) :=
  ⟨fun a => ⟨(star_memLp a).toLp (fun x => star (a.val x))⟩⟩

@[simp] lemma val_zero : (0 : LinftyAlg μ).val = 0 := rfl
@[simp] lemma val_add (a b : LinftyAlg μ) : (a + b).val = a.val + b.val := rfl
@[simp] lemma val_neg (a : LinftyAlg μ) : (-a).val = -a.val := rfl
@[simp] lemma val_sub (a b : LinftyAlg μ) : (a - b).val = a.val - b.val := rfl
@[simp] lemma val_smul (c : ℂ) (a : LinftyAlg μ) : (c • a).val = c • a.val := rfl

lemma coeFn_one : ((1 : LinftyAlg μ).val : S → ℂ) =ᵐ[μ] fun _ => (1 : ℂ) :=
  (memLp_top_const (1 : ℂ)).coeFn_toLp

lemma coeFn_mul (a b : LinftyAlg μ) :
    ((a * b).val : S → ℂ) =ᵐ[μ] fun x => a.val x * b.val x := by
  filter_upwards [Lp.coeFn_lpSMul (p := ∞) (q := ∞) (r := ∞) a.val b.val] with x hx
  change ((a.val • b.val : Lp ℂ ∞ μ) : S → ℂ) x = a.val x * b.val x
  simpa using hx

lemma coeFn_star (a : LinftyAlg μ) :
    ((star a).val : S → ℂ) =ᵐ[μ] fun x => star (a.val x) :=
  (star_memLp a).coeFn_toLp

lemma ext_ae {a b : LinftyAlg μ} (h : (a.val : S → ℂ) =ᵐ[μ] b.val) : a = b :=
  ext (Lp.ext_iff.mpr h)

noncomputable instance : CommRing (LinftyAlg μ) where
  add_assoc a b c := ext (add_assoc a.val b.val c.val)
  zero_add a := ext (zero_add a.val)
  add_zero a := ext (add_zero a.val)
  nsmul := (· • ·)
  nsmul_zero a := ext (zero_nsmul a.val)
  nsmul_succ n a := ext (succ_nsmul a.val n)
  zsmul := (· • ·)
  zsmul_zero' a := ext (zero_zsmul a.val)
  zsmul_succ' n a := ext (by
    show ((n.succ : ℤ) • a.val) = ((n : ℤ) • a.val) + a.val
    rw [Nat.cast_succ, add_zsmul, one_zsmul])
  zsmul_neg' n a := ext (by
    show (Int.negSucc n • a.val) = -(((n + 1 : ℕ) : ℤ) • a.val)
    rw [Int.negSucc_eq, neg_zsmul, Nat.cast_add, Nat.cast_one])
  neg_add_cancel a := ext (neg_add_cancel a.val)
  add_comm a b := ext (add_comm a.val b.val)
  sub_eq_add_neg a b := ext (sub_eq_add_neg a.val b.val)
  mul_assoc a b c := ext_ae <| by
    filter_upwards [coeFn_mul (a * b) c, coeFn_mul a b, coeFn_mul a (b * c), coeFn_mul b c]
      with x h1 h2 h3 h4
    rw [h1, h2, h3, h4, mul_assoc]
  one_mul a := ext_ae <| by
    filter_upwards [coeFn_mul 1 a, coeFn_one] with x h1 h2
    rw [h1, h2, one_mul]
  mul_one a := ext_ae <| by
    filter_upwards [coeFn_mul a 1, coeFn_one] with x h1 h2
    rw [h1, h2, mul_one]
  left_distrib a b c := ext_ae <| by
    filter_upwards [coeFn_mul a (b + c), Lp.coeFn_add b.val c.val,
      Lp.coeFn_add (a * b).val (a * c).val, coeFn_mul a b, coeFn_mul a c] with x h1 h2 h3 h4 h5
    rw [h1, val_add, h2, Pi.add_apply, val_add, h3, Pi.add_apply, h4, h5, mul_add]
  right_distrib a b c := ext_ae <| by
    filter_upwards [coeFn_mul (a + b) c, Lp.coeFn_add a.val b.val,
      Lp.coeFn_add (a * c).val (b * c).val, coeFn_mul a c, coeFn_mul b c] with x h1 h2 h3 h4 h5
    rw [h1, val_add, h2, Pi.add_apply, val_add, h3, Pi.add_apply, h4, h5, add_mul]
  zero_mul a := ext_ae <| by
    filter_upwards [coeFn_mul 0 a, Lp.coeFn_zero ℂ ∞ μ] with x h1 h2
    rw [h1, val_zero, h2, Pi.zero_apply, zero_mul]
  mul_zero a := ext_ae <| by
    filter_upwards [coeFn_mul a 0, Lp.coeFn_zero ℂ ∞ μ] with x h1 h2
    rw [h1, val_zero, h2, Pi.zero_apply, mul_zero]
  mul_comm a b := ext_ae <| by
    filter_upwards [coeFn_mul a b, coeFn_mul b a] with x h1 h2
    rw [h1, h2, mul_comm]

noncomputable instance : NormedCommRing (LinftyAlg μ) where
  toCommRing := inferInstance
  norm a := ‖a.val‖
  dist a b := dist a.val b.val
  dist_self a := dist_self a.val
  dist_comm a b := dist_comm a.val b.val
  dist_triangle a b c := dist_triangle a.val b.val c.val
  edist_dist a b := edist_dist a.val b.val
  eq_of_dist_eq_zero h := ext (eq_of_dist_eq_zero h)
  dist_eq a b := by
    rw [dist_eq_norm, val_add, val_neg, ← sub_eq_neg_add, norm_sub_rev]
  norm_mul_le a b := Lp.norm_smul_le a.val b.val

noncomputable instance : Algebra ℂ (LinftyAlg μ) where
  smul := (· • ·)
  algebraMap :=
    { toFun := fun c => c • (1 : LinftyAlg μ)
      map_one' := ext (one_smul ℂ _)
      map_mul' := fun c d => ext_ae <| by
        filter_upwards [Lp.coeFn_smul (c * d) (1 : LinftyAlg μ).val,
          coeFn_mul (c • 1) (d • 1), Lp.coeFn_smul c (1 : LinftyAlg μ).val,
          Lp.coeFn_smul d (1 : LinftyAlg μ).val, coeFn_one] with x h1 h2 h3 h4 h5
        rw [val_smul, h1, Pi.smul_apply, smul_eq_mul, h2, val_smul, val_smul, h3, h4,
          Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, h5, mul_one, mul_one, mul_one]
      map_zero' := ext (zero_smul ℂ _)
      map_add' := fun c d => ext (add_smul c d _) }
  commutes' c a := mul_comm _ _
  smul_def' c a := ext_ae <| by
    filter_upwards [Lp.coeFn_smul c a.val, coeFn_mul (c • 1) a,
      Lp.coeFn_smul c (1 : LinftyAlg μ).val, coeFn_one] with x h1 h2 h3 h4
    change ((c • a.val : Lp ℂ ∞ μ) : S → ℂ) x = (((c • (1 : LinftyAlg μ)) * a).val : S → ℂ) x
    rw [h1, Pi.smul_apply, smul_eq_mul, h2, val_smul, h3, Pi.smul_apply,
      smul_eq_mul, h4, mul_one]

noncomputable instance : NormedAlgebra ℂ (LinftyAlg μ) where
  norm_smul_le c a := (norm_smul c a.val).le

noncomputable instance : StarRing (LinftyAlg μ) where
  star_involutive a := ext_ae <| by
    filter_upwards [coeFn_star (star a), coeFn_star a] with x h1 h2
    rw [h1, h2, star_star]
  star_mul a b := ext_ae <| by
    filter_upwards [coeFn_star (a * b), coeFn_mul a b,
      coeFn_mul (star b) (star a), coeFn_star a, coeFn_star b] with x h1 h2 h3 h4 h5
    rw [h1, h2, h3, h4, h5, star_mul]
  star_add a b := ext_ae <| by
    filter_upwards [coeFn_star (a + b), Lp.coeFn_add a.val b.val,
      Lp.coeFn_add (star a).val (star b).val, coeFn_star a, coeFn_star b] with x h1 h2 h3 h4 h5
    rw [h1, val_add, h2, Pi.add_apply, val_add, h3, Pi.add_apply, h4, h5, star_add]

noncomputable instance : StarModule ℂ (LinftyAlg μ) where
  star_smul c a := ext_ae <| by
    filter_upwards [coeFn_star (c • a), Lp.coeFn_smul c a.val,
      Lp.coeFn_smul (star c) (star a).val, coeFn_star a] with x h1 h2 h3 h4
    rw [h1, val_smul, h2, Pi.smul_apply, smul_eq_mul, val_smul, h3, Pi.smul_apply,
      smul_eq_mul, h4, star_mul']

noncomputable instance : CStarRing (LinftyAlg μ) where
  norm_mul_self_le a := by
    have hle : ∀ᵐ x ∂μ, ‖a.val x‖ ≤ Real.sqrt ‖star a * a‖ := by
      filter_upwards [ae_norm_le_norm_Lp (star a * a).val, coeFn_mul (star a) a,
        coeFn_star a] with x h1 h2 h3
      have hsq : ‖a.val x‖ ^ 2 ≤ ‖star a * a‖ := by
        calc ‖a.val x‖ ^ 2 = ‖a.val x‖ * ‖a.val x‖ := sq _
          _ = ‖star (a.val x) * a.val x‖ := by rw [norm_mul, norm_star]
          _ = ‖((star a * a).val : S → ℂ) x‖ := by rw [h2, h3]
          _ ≤ ‖(star a * a).val‖ := h1
          _ = ‖star a * a‖ := rfl
      exact Real.le_sqrt_of_sq_le hsq
    have hnorm : ‖a.val‖ ≤ Real.sqrt ‖star a * a‖ :=
      norm_le_of_ae_bound_top (Real.sqrt_nonneg _) hle
    have hnn : 0 ≤ ‖star a * a‖ := norm_nonneg _
    calc ‖a‖ * ‖a‖ = ‖a.val‖ ^ 2 := (sq _).symm
      _ ≤ (Real.sqrt ‖star a * a‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ = ‖star a * a‖ := Real.sq_sqrt hnn

noncomputable instance : CompleteSpace (LinftyAlg μ) := by
  let e : LinftyAlg μ ≃ᵢ Lp ℂ ∞ μ :=
    { toFun := LinftyAlg.val
      invFun := LinftyAlg.mk
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      isometry_toFun := Isometry.of_dist_eq fun _ _ => rfl }
  exact e.completeSpace_iff.mpr inferInstance

noncomputable instance : CommCStarAlgebra (LinftyAlg μ) where

lemma norm_val (a : LinftyAlg μ) : ‖a‖ = ‖a.val‖ := rfl

lemma indicator_span_dense [IsFiniteMeasure μ] (a : LinftyAlg μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (c : Fin n → ℂ) (E : Fin n → Set S) (hE : ∀ i, MeasurableSet (E i)),
      ‖a - ∑ i : Fin n, c i • (⟨indLp μ (hE i)⟩ : LinftyAlg μ)‖ ≤ ε := by
  let g : S → ℂ := (Lp.aestronglyMeasurable a.val).mk a.val
  have hg_meas : Measurable g := (Lp.aestronglyMeasurable a.val).stronglyMeasurable_mk.measurable
  have hg_ae : (a.val : S → ℂ) =ᵐ[μ] g := (Lp.aestronglyMeasurable a.val).ae_eq_mk
  let M : ℝ := ‖a.val‖ + 1
  have hM : 0 < M := by positivity
  obtain ⟨K, hK⟩ := exists_nat_gt (4 * M / ε)
  let N : ℕ := K + 1
  have hN_pos : (0 : ℝ) < N := by positivity
  let step : ℝ := 2 * M / N
  have hstep_pos : 0 < step := by positivity
  have h2step : 2 * step ≤ ε := by
    have h1 : 4 * M / ε < N := by dsimp only [N]; push_cast; linarith
    have h2 : 4 * M < N * ε := (div_lt_iff₀ hε).mp h1
    dsimp only [step]
    rw [mul_div_assoc', div_le_iff₀ hN_pos]
    linarith
  let xPt : Fin N → ℝ := fun i => -M + (i.1 : ℝ) * step
  let cell : Fin N × Fin N → Set S := fun p =>
    (fun s => (g s).re) ⁻¹' Set.Ico (xPt p.1) (xPt p.1 + step) ∩
    (fun s => (g s).im) ⁻¹' Set.Ico (xPt p.2) (xPt p.2 + step)
  have hcell_meas : ∀ p : Fin N × Fin N, MeasurableSet (cell p) := fun p =>
    (Complex.continuous_re.measurable.comp hg_meas measurableSet_Ico).inter
      (Complex.continuous_im.measurable.comp hg_meas measurableSet_Ico)
  let cVal : Fin N × Fin N → ℂ := fun p => ⟨xPt p.1, xPt p.2⟩
  let eqv : Fin (N * N) ≃ Fin N × Fin N := finProdFinEquiv.symm
  refine ⟨N * N, cVal ∘ eqv, cell ∘ eqv, fun i => hcell_meas (eqv i), ?_⟩
  change ‖a.val - (∑ i : Fin (N * N), cVal (eqv i) • (⟨indLp μ (hcell_meas (eqv i))⟩ : LinftyAlg μ)).val‖ ≤ ε
  have hval_sum : (∑ i : Fin (N * N), cVal (eqv i) • (⟨indLp μ (hcell_meas (eqv i))⟩ : LinftyAlg μ)).val =
      ∑ p : Fin N × Fin N, cVal p • indLp μ (hcell_meas p) := by
    let valHom : LinftyAlg μ →+ Lp ℂ ∞ μ := ⟨⟨LinftyAlg.val, rfl⟩, fun _ _ => rfl⟩
    change valHom (∑ i : Fin (N * N), cVal (eqv i) • ⟨indLp μ (hcell_meas (eqv i))⟩) = _
    rw [map_sum]
    exact Equiv.sum_comp eqv (fun p => cVal p • indLp μ (hcell_meas p))
  rw [hval_sum]
  refine norm_le_of_ae_bound_top hε.le ?_
  have hterm : ∀ p : Fin N × Fin N, ((cVal p • indLp μ (hcell_meas p) : Lp ℂ ∞ μ) : S → ℂ) =ᵐ[μ]
      fun s => cVal p * (cell p).indicator (fun _ => (1 : ℂ)) s := fun p => by
    filter_upwards [Lp.coeFn_smul (cVal p) (indLp μ (hcell_meas p)),
      coeFn_indLp μ (hcell_meas p)] with s h1 h2
    rw [h1, Pi.smul_apply, smul_eq_mul, h2]
  filter_upwards [Lp.coeFn_sub a.val (∑ p : Fin N × Fin N, cVal p • indLp μ (hcell_meas p)),
    coeFn_finset_sum_Lp Finset.univ (fun p : Fin N × Fin N => cVal p • indLp μ (hcell_meas p)),
    ae_all_iff.mpr hterm, hg_ae, ae_norm_le_norm_Lp a.val] with s h1 h2 h3 h4 h5
  rw [h1, Pi.sub_apply, h2, h4]
  have hnorm_g : ‖g s‖ < M := by
    rw [← h4]; dsimp only [M]; linarith
  have hre_lt : (g s).re < M := lt_of_le_of_lt (Complex.re_le_norm _) hnorm_g
  have hre_ge : -M ≤ (g s).re := by
    have h := Complex.abs_re_le_norm (g s)
    linarith [neg_abs_le (g s).re]
  have him_lt : (g s).im < M := lt_of_le_of_lt (Complex.im_le_norm _) hnorm_g
  have him_ge : -M ≤ (g s).im := by
    have h := Complex.abs_im_le_norm (g s)
    linarith [neg_abs_le (g s).im]
  have hex_coord : ∀ r : ℝ, -M ≤ r → r < M →
      ∃ i : Fin N, xPt i ≤ r ∧ r < xPt i + step := by
    intro r hr1 hr2
    let idx : ℕ := Nat.floor ((r + M) / step)
    have hnonneg : 0 ≤ (r + M) / step := div_nonneg (by linarith) hstep_pos.le
    have hltN : (r + M) / step < N := by
      rw [div_lt_iff₀ hstep_pos]
      have : (N : ℝ) * step = 2 * M := by dsimp only [step]; field_simp
      linarith
    have hidx_lt : idx < N := (Nat.floor_lt hnonneg).mpr hltN
    refine ⟨⟨idx, hidx_lt⟩, ?_, ?_⟩
    · dsimp only [xPt]
      have hfl : (idx : ℝ) ≤ (r + M) / step := Nat.floor_le hnonneg
      have := (le_div_iff₀ hstep_pos).mp hfl
      linarith
    · dsimp only [xPt]
      have hfl : (r + M) / step < (idx : ℝ) + 1 := Nat.lt_floor_add_one _
      have := (div_lt_iff₀ hstep_pos).mp hfl
      linarith
  rcases hex_coord (g s).re hre_ge hre_lt with ⟨i₀, hi₀1, hi₀2⟩
  rcases hex_coord (g s).im him_ge him_lt with ⟨j₀, hj₀1, hj₀2⟩
  let p₀ : Fin N × Fin N := (i₀, j₀)
  have hmem₀ : s ∈ cell p₀ := ⟨⟨hi₀1, hi₀2⟩, ⟨hj₀1, hj₀2⟩⟩
  have huniq : ∀ p : Fin N × Fin N, p ≠ p₀ → s ∉ cell p := by
    intro p hp hmem
    have hcoord_eq : ∀ {a b : Fin N} {r : ℝ},
        xPt a ≤ r → r < xPt a + step → xPt b ≤ r → r < xPt b + step → a = b := by
      intro a b r ha1 ha2 hb1 hb2
      apply Fin.ext
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : (a.1 : ℝ) + 1 ≤ b.1 := by exact_mod_cast Nat.succ_le_of_lt hlt
        dsimp only [xPt] at ha2 hb1
        nlinarith
      · have hle : (b.1 : ℝ) + 1 ≤ a.1 := by exact_mod_cast Nat.succ_le_of_lt hgt
        dsimp only [xPt] at ha1 hb2
        nlinarith
    exact hp (Prod.ext (hcoord_eq hmem.1.1 hmem.1.2 hi₀1 hi₀2)
      (hcoord_eq hmem.2.1 hmem.2.2 hj₀1 hj₀2))
  have hsum_eq : ∑ p : Fin N × Fin N, (cVal p • indLp μ (hcell_meas p) : Lp ℂ ∞ μ) s = cVal p₀ := by
    rw [Finset.sum_congr rfl fun p _ => h3 p, Finset.sum_eq_single p₀]
    · simp [hmem₀]
    · intro p _ hp; simp [huniq p hp]
    · intro h; exact absurd (Finset.mem_univ p₀) h
  rw [hsum_eq]
  calc ‖g s - cVal p₀‖
    _ ≤ |(g s - cVal p₀).re| + |(g s - cVal p₀).im| := Complex.norm_le_abs_re_add_abs_im _
    _ = |(g s).re - xPt i₀| + |(g s).im - xPt j₀| := by simp [cVal, p₀]
    _ ≤ step + step := by
      have hre_abs : |(g s).re - xPt i₀| ≤ step := by
        rw [abs_of_nonneg (by linarith)]; linarith
      have him_abs : |(g s).im - xPt j₀| ≤ step := by
        rw [abs_of_nonneg (by linarith)]; linarith
      linarith
    _ = 2 * step := by ring
    _ ≤ ε := h2step

lemma exists_ind_ne_of_character_ne [IsFiniteMeasure μ]
    {χ₁ χ₂ : WeakDual.characterSpace ℂ (LinftyAlg μ)} (hne : χ₁ ≠ χ₂) :
    ∃ (E : Set S) (hE : MeasurableSet E),
      χ₁ ⟨indLp μ hE⟩ ≠ χ₂ ⟨indLp μ hE⟩ := by
  by_contra hall
  push Not at hall
  apply hne
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro a
  apply eq_of_forall_dist_le
  intro ε hε
  let φ₁ : StrongDual ℂ (LinftyAlg μ) := χ₁.1
  let φ₂ : StrongDual ℂ (LinftyAlg μ) := χ₂.1
  let M : ℝ := ‖φ₁‖ + ‖φ₂‖ + 1
  have hM : 0 < M := by positivity
  obtain ⟨n, c, E, hE, happrox⟩ := indicator_span_dense a (div_pos hε hM)
  let s : LinftyAlg μ := ∑ i : Fin n, c i • ⟨indLp μ (hE i)⟩
  have hEq : φ₁ s = φ₂ s := by
    dsimp only [s]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_smul]
    exact congrArg (c i • ·) (hall (E i) (hE i))
  have hsub : φ₁ a - φ₂ a = φ₁ (a - s) - φ₂ (a - s) := by
    rw [map_sub, map_sub, hEq]; ring
  change dist (φ₁ a) (φ₂ a) ≤ ε
  rw [dist_eq_norm, hsub]
  calc ‖φ₁ (a - s) - φ₂ (a - s)‖
    _ ≤ ‖φ₁ (a - s)‖ + ‖φ₂ (a - s)‖ := norm_sub_le _ _
    _ ≤ ‖φ₁‖ * ‖a - s‖ + ‖φ₂‖ * ‖a - s‖ :=
      add_le_add (φ₁.le_opNorm _) (φ₂.le_opNorm _)
    _ = (‖φ₁‖ + ‖φ₂‖) * ‖a - s‖ := (add_mul _ _ _).symm
    _ ≤ M * (ε / M) := by
      refine mul_le_mul (by dsimp only [M]; linarith) happrox (norm_nonneg _) hM.le
    _ = ε := mul_div_cancel₀ _ hM.ne'

end LinftyAlg

section OnePointAndPi

variable {S : Type u} [TopologicalSpace S] [T2Space S]

lemma coclosedCompact_eq_cocompact_t2 :
    Filter.coclosedCompact S = Filter.cocompact S := by
  ext s
  rw [Filter.hasBasis_coclosedCompact.mem_iff, Filter.hasBasis_cocompact.mem_iff]
  exact ⟨fun ⟨K, ⟨_, hKc⟩, hKs⟩ => ⟨K, hKc, hKs⟩,
    fun ⟨K, hKc, hKs⟩ => ⟨K, ⟨hKc.isClosed, hKc⟩, hKs⟩⟩

/-- Extend `f : C₀(S, ℂ)` to `C(OnePoint S, ℂ)` by `0` at `OnePoint.infty`. -/
noncomputable def c0ToOnePoint (f : C₀(S, ℂ)) : C(OnePoint S, ℂ) :=
  OnePoint.continuousMapMk f.toContinuousMap 0 <| by
    rw [coclosedCompact_eq_cocompact_t2]
    exact f.zero_at_infty'

@[simp] lemma c0ToOnePoint_coe (f : C₀(S, ℂ)) (s : S) :
    c0ToOnePoint f s = f s := rfl

@[simp] lemma c0ToOnePoint_infty (f : C₀(S, ℂ)) : c0ToOnePoint f OnePoint.infty = 0 := rfl

/-- Extract the `C₀(S, ℂ)` part `(g - g ∞)|_S` of `g : C(OnePoint S, ℂ)`. -/
noncomputable def onePointToC0 (g : C(OnePoint S, ℂ)) : C₀(S, ℂ) where
  toFun s := g s - g OnePoint.infty
  continuous_toFun := (g.continuous.comp OnePoint.continuous_coe).sub continuous_const
  zero_at_infty' := by
    have hcont : Filter.Tendsto (fun s : S => g s) (Filter.coclosedCompact S) (nhds (g OnePoint.infty)) :=
      (OnePoint.continuous_iff g).mp g.continuous |>.1
    rw [coclosedCompact_eq_cocompact_t2] at hcont
    have h1 := hcont.sub (tendsto_const_nhds (x := g OnePoint.infty))
    rwa [sub_self] at h1

@[simp] lemma onePointToC0_apply (g : C(OnePoint S, ℂ)) (s : S) :
    onePointToC0 g s = g s - g OnePoint.infty := rfl

lemma c0ToOnePoint_onePointToC0 (g : C(OnePoint S, ℂ)) :
    c0ToOnePoint (onePointToC0 g) + ContinuousMap.const (OnePoint S) (g OnePoint.infty) = g := by
  ext x
  cases x with
  | infty => simp
  | coe s => simp

lemma onePointToC0_c0ToOnePoint (f : C₀(S, ℂ)) :
    onePointToC0 (c0ToOnePoint f) = f := by
  ext s; simp

lemma norm_onePointToC0_le (g : C(OnePoint S, ℂ)) :
    ‖onePointToC0 g‖ ≤ 2 * ‖g‖ := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm, BoundedContinuousFunction.norm_le (by positivity)]
  intro s
  change ‖g s - g OnePoint.infty‖ ≤ 2 * ‖g‖
  calc ‖g s - g OnePoint.infty‖ ≤ ‖g s‖ + ‖g OnePoint.infty‖ := norm_sub_le _ _
    _ ≤ ‖g‖ + ‖g‖ := add_le_add (ContinuousMap.norm_coe_le_norm g _) (ContinuousMap.norm_coe_le_norm g _)
    _ = 2 * ‖g‖ := by ring

lemma norm_c0ToOnePoint (f : C₀(S, ℂ)) : ‖c0ToOnePoint f‖ = ‖f‖ := by
  apply le_antisymm
  · rw [ContinuousMap.norm_le _ (norm_nonneg f)]
    intro x
    cases x with
    | infty => simp
    | coe s =>
      change ‖f s‖ ≤ ‖f‖
      simpa [ZeroAtInftyContinuousMap.norm_toBCF_eq_norm] using f.toBCF.norm_coe_le_norm s
  · rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm, BoundedContinuousFunction.norm_le (norm_nonneg _)]
    intro s
    exact ContinuousMap.norm_coe_le_norm (c0ToOnePoint f) (s : OnePoint S)

variable [MeasurableSpace S] [BorelSpace S]

noncomputable def phiOnePointFun (μ : Measure S) (g : C(OnePoint S, ℂ)) : LinftyAlg μ :=
  let f : BoundedContinuousFunction S ℂ := (onePointToC0 g).toBCF
  ⟨(BoundedContinuousFunction.memLp_top (μ := μ) f).toLp f⟩ + (g OnePoint.infty) • (1 : LinftyAlg μ)

lemma coeFn_phiOnePointFun (μ : Measure S) (g : C(OnePoint S, ℂ)) :
    ((phiOnePointFun μ g).val : S → ℂ) =ᵐ[μ] fun s => g s := by
  filter_upwards [Lp.coeFn_add ((BoundedContinuousFunction.memLp_top (μ := μ) (onePointToC0 g).toBCF).toLp _)
      ((g OnePoint.infty) • (1 : LinftyAlg μ)).val,
    (BoundedContinuousFunction.memLp_top (μ := μ) (onePointToC0 g).toBCF).coeFn_toLp,
    Lp.coeFn_smul (g OnePoint.infty) (1 : LinftyAlg μ).val, LinftyAlg.coeFn_one] with s h1 h2 h3 h4
  change (((BoundedContinuousFunction.memLp_top (μ := μ) (onePointToC0 g).toBCF).toLp _ +
    ((g OnePoint.infty) • (1 : LinftyAlg μ)).val : Lp ℂ ∞ μ) : S → ℂ) s = g s
  rw [h1, Pi.add_apply, h2, LinftyAlg.val_smul, h3, Pi.smul_apply, smul_eq_mul, h4, mul_one]
  change (g s - g OnePoint.infty) + g OnePoint.infty = g s; ring

/-- Unital `⋆`-algebra homomorphism `C(OnePoint S, ℂ) →⋆ₐ[ℂ] LinftyAlg μ`. -/
noncomputable def phiOnePoint (μ : Measure S) : C(OnePoint S, ℂ) →⋆ₐ[ℂ] LinftyAlg μ where
  toFun := phiOnePointFun μ
  map_one' := LinftyAlg.ext_ae <| by
    filter_upwards [coeFn_phiOnePointFun μ 1, LinftyAlg.coeFn_one] with s h1 h2
    rw [h1, h2]; rfl
  map_mul' g₁ g₂ := LinftyAlg.ext_ae <| by
    filter_upwards [coeFn_phiOnePointFun μ (g₁ * g₂), LinftyAlg.coeFn_mul _ _,
      coeFn_phiOnePointFun μ g₁, coeFn_phiOnePointFun μ g₂] with s h1 h2 h3 h4
    rw [h1, h2, h3, h4]; rfl
  map_zero' := LinftyAlg.ext_ae <| by
    filter_upwards [coeFn_phiOnePointFun μ 0, Lp.coeFn_zero ℂ ∞ μ] with s h1 h2
    rw [h1, LinftyAlg.val_zero, h2]; rfl
  map_add' g₁ g₂ := LinftyAlg.ext_ae <| by
    filter_upwards [coeFn_phiOnePointFun μ (g₁ + g₂), Lp.coeFn_add (phiOnePointFun μ g₁).val (phiOnePointFun μ g₂).val,
      coeFn_phiOnePointFun μ g₁, coeFn_phiOnePointFun μ g₂] with s h1 h2 h3 h4
    rw [h1, LinftyAlg.val_add, h2, Pi.add_apply, h3, h4]; rfl
  commutes' c := LinftyAlg.ext_ae <| by
    filter_upwards [coeFn_phiOnePointFun μ (algebraMap ℂ C(OnePoint S, ℂ) c),
      Lp.coeFn_smul c (1 : LinftyAlg μ).val, LinftyAlg.coeFn_one] with s h1 h2 h3
    change ((phiOnePointFun μ (algebraMap ℂ C(OnePoint S, ℂ) c)).val : S → ℂ) s =
      ((c • (1 : LinftyAlg μ).val : Lp ℂ ∞ μ) : S → ℂ) s
    rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, mul_one]; rfl
  map_star' g := LinftyAlg.ext_ae <| by
    filter_upwards [coeFn_phiOnePointFun μ (star g), LinftyAlg.coeFn_star (phiOnePointFun μ g),
      coeFn_phiOnePointFun μ g] with s h1 h2 h3
    rw [h1, h2, h3]; rfl

lemma coeFn_phiOnePoint (μ : Measure S) (g : C(OnePoint S, ℂ)) :
    ((phiOnePoint μ g).val : S → ℂ) =ᵐ[μ] fun s => g s :=
  coeFn_phiOnePointFun μ g

lemma phiOnePoint_c0ToOnePoint_mul (μ : Measure S) (f : C₀(S, ℂ)) (g : Lp ℂ ∞ μ) :
    (phiOnePoint μ (c0ToOnePoint f) * ⟨g⟩).val = c0LinftyAction μ f g := by
  apply Lp.ext_iff.mpr
  filter_upwards [LinftyAlg.coeFn_mul (phiOnePoint μ (c0ToOnePoint f)) ⟨g⟩,
    coeFn_phiOnePoint μ (c0ToOnePoint f), coeFn_c0LinftyAction μ f g] with s h1 h2 h3
  rw [h1, h2, h3, c0ToOnePoint_coe]

/-- The Gelfand projection `π : Spec(L_∞(S, μ)) → OnePoint S`. -/
noncomputable def gelfandPi [LocallyCompactSpace S] (μ : Measure S) :
    C(WeakDual.characterSpace ℂ (LinftyAlg μ), OnePoint S) :=
  (⟨(WeakDual.CharacterSpace.homeoEval (OnePoint S) ℂ).symm,
    (WeakDual.CharacterSpace.homeoEval (OnePoint S) ℂ).symm.continuous⟩ :
      C(WeakDual.characterSpace ℂ C(OnePoint S, ℂ), OnePoint S)).comp
    (WeakDual.CharacterSpace.compContinuousMap (phiOnePoint μ))

lemma gelfandPi_apply_eval [LocallyCompactSpace S] (μ : Measure S)
    (χ : WeakDual.characterSpace ℂ (LinftyAlg μ)) (g : C(OnePoint S, ℂ)) :
    g (gelfandPi μ χ) = χ (phiOnePoint μ g) := by
  have h : WeakDual.CharacterSpace.homeoEval (OnePoint S) ℂ (gelfandPi μ χ) =
      WeakDual.CharacterSpace.compContinuousMap (phiOnePoint μ) χ :=
    (WeakDual.CharacterSpace.homeoEval (OnePoint S) ℂ).apply_symm_apply _
  have h2 := congrArg (fun ψ : WeakDual.characterSpace ℂ C(OnePoint S, ℂ) => ψ g) h
  exact h2

omit [T2Space S] [MeasurableSpace S] [BorelSpace S] in
lemma tendsto_cocompact_of_compact_tsupport {fR : C(S, ℝ)} (hfR : IsCompact (tsupport fR)) :
    Filter.Tendsto fR (Filter.cocompact S) (nhds 0) := by
  rw [tendsto_nhds]
  intro U hU h0
  exact Filter.mem_cocompact.mpr ⟨tsupport fR, hfR, fun x hx =>
    Set.mem_preimage.mpr (by rw [image_eq_zero_of_notMem_tsupport hx]; exact h0)⟩

lemma fiber_bound_of_uniform_multiplicity [LocallyCompactSpace S] (μ : Measure S) [IsFiniteMeasure μ]
    {N : ℕ}
    (hS : ∀ s : S, essentialMultiplicity μ s ≤ N)
    (hInf : essentialMultiplicityAtInfty μ ≤ N) :
    ∀ (y : OnePoint S) (x : Fin (N + 1) → WeakDual.characterSpace ℂ (LinftyAlg μ)),
      Function.Injective x → (∀ i, gelfandPi μ (x i) = y) → False := by
  intro y x hx_inj hx_fib
  have hchi_ind : ∀ (χ : WeakDual.characterSpace ℂ (LinftyAlg μ)) {A : Set S}
      (hA : MeasurableSet A), χ ⟨indLp μ hA⟩ = 0 ∨ χ ⟨indLp μ hA⟩ = 1 := by
    intro χ A hA
    have hidem : (⟨indLp μ hA⟩ : LinftyAlg μ) * ⟨indLp μ hA⟩ = ⟨indLp μ hA⟩ := by
      apply LinftyAlg.ext_ae
      filter_upwards [LinftyAlg.coeFn_mul ⟨indLp μ hA⟩ ⟨indLp μ hA⟩, coeFn_indLp μ hA] with s h1 h2
      rw [h1, h2]
      by_cases hs : s ∈ A <;> simp [hs]
    have hmul : χ ⟨indLp μ hA⟩ * χ ⟨indLp μ hA⟩ = χ ⟨indLp μ hA⟩ := by
      rw [← map_mul, hidem]
    have hfac : χ ⟨indLp μ hA⟩ * (χ ⟨indLp μ hA⟩ - 1) = 0 := by linear_combination hmul
    rcases mul_eq_zero.mp hfac with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  have hind_compl : ∀ {A : Set S} (hA : MeasurableSet A),
      (⟨indLp μ hA⟩ : LinftyAlg μ) + ⟨indLp μ hA.compl⟩ = 1 := by
    intro A hA
    apply LinftyAlg.ext_ae
    filter_upwards [Lp.coeFn_add (indLp μ hA) (indLp μ hA.compl), coeFn_indLp μ hA,
      coeFn_indLp μ hA.compl, LinftyAlg.coeFn_one] with s h1 h2 h3 h4
    rw [LinftyAlg.val_add, h1, Pi.add_apply, h2, h3, h4]
    by_cases hs : s ∈ A <;> simp [hs]
  have hind_inter : ∀ {A B : Set S} (hA : MeasurableSet A) (hB : MeasurableSet B),
      (⟨indLp μ hA⟩ : LinftyAlg μ) * ⟨indLp μ hB⟩ = ⟨indLp μ (hA.inter hB)⟩ := by
    intro A B hA hB
    apply LinftyAlg.ext_ae
    filter_upwards [LinftyAlg.coeFn_mul ⟨indLp μ hA⟩ ⟨indLp μ hB⟩, coeFn_indLp μ hA,
      coeFn_indLp μ hB, coeFn_indLp μ (hA.inter hB)] with s h1 h2 h3 h4
    rw [h1, h2, h3, h4]
    by_cases hsA : s ∈ A <;> by_cases hsB : s ∈ B <;> simp [hsA, hsB]
  have hind_diff : ∀ {A B : Set S} (hA : MeasurableSet A) (hB : MeasurableSet B),
      (⟨indLp μ (hA.diff hB)⟩ : LinftyAlg μ) = ⟨indLp μ hA⟩ * (1 - ⟨indLp μ hB⟩) := by
    intro A B hA hB
    apply LinftyAlg.ext_ae
    filter_upwards [coeFn_indLp μ (hA.diff hB),
      LinftyAlg.coeFn_mul ⟨indLp μ hA⟩ (1 - ⟨indLp μ hB⟩),
      coeFn_indLp μ hA, Lp.coeFn_sub (1 : LinftyAlg μ).val (indLp μ hB),
      LinftyAlg.coeFn_one, coeFn_indLp μ hB] with t h1 h2 h3 h4 h5 h6
    rw [h1, h2, h3, LinftyAlg.val_sub, h4, Pi.sub_apply, h5, h6]
    by_cases htA : t ∈ A <;> by_cases htB : t ∈ B <;> simp [htA, htB]
  have hind_eq_zero : ∀ {A : Set S} (hA : MeasurableSet A), μ A = 0 →
      (⟨indLp μ hA⟩ : LinftyAlg μ) = 0 := by
    intro A hA h0
    have hnot : ∀ᵐ t ∂μ, t ∉ A := by
      rw [MeasureTheory.ae_iff]
      simpa using h0
    apply LinftyAlg.ext_ae
    filter_upwards [coeFn_indLp μ hA, Lp.coeFn_zero ℂ ∞ μ, hnot] with t h1 h2 h3
    rw [h1, LinftyAlg.val_zero, h2, Pi.zero_apply, Set.indicator_of_notMem h3]
  have hpair : ∀ (i j : Fin (N + 1)), i ≠ j →
      ∃ (A : Set S) (hA : MeasurableSet A), x i ⟨indLp μ hA⟩ = 1 ∧ x j ⟨indLp μ hA⟩ = 0 := by
    intro i j hij
    obtain ⟨A, hA, hne⟩ := LinftyAlg.exists_ind_ne_of_character_ne (hx_inj.ne hij)
    rcases hchi_ind (x i) hA with hi0 | hi1 <;> rcases hchi_ind (x j) hA with hj0 | hj1
    · exact absurd (hi0.trans hj0.symm) hne
    · refine ⟨Aᶜ, hA.compl, ?_, ?_⟩
      · have hmap := congrArg (fun a => x i a) (hind_compl hA)
        rw [map_add, map_one, hi0, zero_add] at hmap
        exact hmap
      · have hmap := congrArg (fun a => x j a) (hind_compl hA)
        rw [map_add, map_one, hj1] at hmap
        linear_combination hmap
    · exact ⟨A, hA, hi1, hj0⟩
    · exact absurd (hi1.trans hj1.symm) hne
  have hsep_all : ∀ i : Fin (N + 1), ∃ (A : Set S) (hA : MeasurableSet A),
      x i ⟨indLp μ hA⟩ = 1 ∧ ∀ j : Fin (N + 1), j ≠ i → x j ⟨indLp μ hA⟩ = 0 := by
    intro i
    let B : Fin (N + 1) → Set S := fun j =>
      if h : i = j then Set.univ else (hpair i j h).choose
    have hBm : ∀ j, MeasurableSet (B j) := fun j => by
      dsimp only [B]; split_ifs with h
      · exact MeasurableSet.univ
      · exact (hpair i j h).choose_spec.choose
    let A : Set S := ⋂ j : Fin (N + 1), B j
    have hAm : MeasurableSet A := MeasurableSet.iInter hBm
    have hprod : ∀ (s : Finset (Fin (N + 1))),
        (⟨indLp μ (MeasurableSet.biInter s.countable_toSet fun j _ => hBm j)⟩ : LinftyAlg μ) =
          ∏ j ∈ s, (⟨indLp μ (hBm j)⟩ : LinftyAlg μ) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        apply LinftyAlg.ext_ae
        filter_upwards [coeFn_indLp μ (MeasurableSet.biInter Finset.empty.countable_toSet fun j _ => hBm j),
          LinftyAlg.coeFn_one] with t h1 h2
        rw [h1, Finset.prod_empty, h2]
        rw [Set.indicator_of_mem]
        simp only [Set.mem_iInter, Finset.mem_coe]
        intro j hj
        exact False.elim (Finset.notMem_empty j hj)
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, ← ih, hind_inter]
        apply LinftyAlg.ext_ae
        filter_upwards [coeFn_indLp μ (MeasurableSet.biInter (insert a s).countable_toSet fun j _ => hBm j),
          coeFn_indLp μ ((hBm a).inter (MeasurableSet.biInter s.countable_toSet fun j _ => hBm j))]
          with t h1 h2
        rw [h1, h2]
        have hset : (⋂ j ∈ (↑(insert a s) : Set (Fin (N + 1))), B j) =
            B a ∩ ⋂ j ∈ (↑s : Set (Fin (N + 1))), B j := by
          ext z; simp
        rw [hset]
    have hA_eq : (⟨indLp μ hAm⟩ : LinftyAlg μ) = ∏ j : Fin (N + 1), ⟨indLp μ (hBm j)⟩ := by
      rw [← hprod Finset.univ]
      apply LinftyAlg.ext_ae
      filter_upwards [coeFn_indLp μ hAm,
        coeFn_indLp μ (MeasurableSet.biInter Finset.univ.countable_toSet fun j _ => hBm j)]
        with t h1 h2
      rw [h1, h2]
      have hset : A = ⋂ j ∈ (↑(Finset.univ : Finset (Fin (N + 1))) : Set (Fin (N + 1))), B j := by
        ext z; simp [A]
      rw [hset]
    refine ⟨A, hAm, ?_, ?_⟩
    · rw [hA_eq, map_prod]
      refine Finset.prod_eq_one fun j _ => ?_
      dsimp only [B]
      split_ifs with h
      · have h1 : (⟨indLp μ MeasurableSet.univ⟩ : LinftyAlg μ) = 1 := by
          apply LinftyAlg.ext_ae
          filter_upwards [coeFn_indLp μ MeasurableSet.univ, LinftyAlg.coeFn_one] with t ht1 ht2
          simpa [ht2] using ht1
        rw [h1, map_one]
      · exact (hpair i j h).choose_spec.choose_spec.1
    · intro j hji
      rw [hA_eq, map_prod]
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      have hij : i ≠ j := hji.symm
      dsimp only [B]
      simp only [hij, ↓reduceDIte]
      exact (hpair i j hij).choose_spec.choose_spec.2
  choose A hAm hA1 hA0 using hsep_all
  let E : Fin (N + 1) → Set S := fun i => A i \ ⋃ (j : Fin (N + 1)) (_ : j ≠ i), A j
  have hEm : ∀ i, MeasurableSet (E i) := fun i =>
    (hAm i).diff (MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => hAm j)
  have hEd : Pairwise (fun i j => Disjoint (E i) (E j)) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro s hsi hsj
    exact hsi.2 (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hij.symm, hsj.1⟩⟩)
  have hEx : ∀ i : Fin (N + 1), x i ⟨indLp μ (hEm i)⟩ = 1 := by
    intro i
    let U : Set S := ⋃ (j : Fin (N + 1)) (_ : j ≠ i), A j
    have hUm : MeasurableSet U := MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => hAm j
    have hU0 : x i ⟨indLp μ hUm⟩ = 0 := by
      have hstep : ∀ (s : Finset (Fin (N + 1))),
          (⟨indLp μ (MeasurableSet.biUnion s.countable_toSet fun j _ => hAm j).compl⟩ : LinftyAlg μ) =
            ∏ j ∈ s, (1 - (⟨indLp μ (hAm j)⟩ : LinftyAlg μ)) := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
          apply LinftyAlg.ext_ae
          filter_upwards [coeFn_indLp μ (MeasurableSet.biUnion Finset.empty.countable_toSet fun j _ => hAm j).compl,
            LinftyAlg.coeFn_one] with t ht1 ht2
          rw [ht1, Finset.prod_empty, ht2]
          rw [Set.indicator_of_mem]
          simp only [Set.mem_compl_iff, Set.mem_iUnion, Finset.mem_coe, not_exists]
          intro j hj
          exact False.elim (Finset.notMem_empty j hj)
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, ← ih]
          apply LinftyAlg.ext_ae
          filter_upwards [coeFn_indLp μ (MeasurableSet.biUnion (insert a s).countable_toSet fun j _ => hAm j).compl,
            LinftyAlg.coeFn_mul (1 - ⟨indLp μ (hAm a)⟩) ⟨indLp μ (MeasurableSet.biUnion s.countable_toSet fun j _ => hAm j).compl⟩,
            Lp.coeFn_sub (1 : LinftyAlg μ).val (indLp μ (hAm a)), LinftyAlg.coeFn_one,
            coeFn_indLp μ (hAm a),
            coeFn_indLp μ (MeasurableSet.biUnion s.countable_toSet fun j _ => hAm j).compl]
            with t ht1 ht2 ht3 ht4 ht5 ht6
          rw [ht1, ht2, LinftyAlg.val_sub, ht3, Pi.sub_apply, ht4, ht5, ht6]
          have hset : (⋃ b ∈ (↑(insert a s) : Set (Fin (N + 1))), A b)ᶜ =
              (A a)ᶜ ∩ (⋃ b ∈ (↑s : Set (Fin (N + 1))), A b)ᶜ := by
            ext z; simp
          rw [hset]
          by_cases hta : t ∈ A a
          · have h1 : t ∉ (A a)ᶜ ∩ (⋃ b ∈ (↑s : Set (Fin (N + 1))), A b)ᶜ := fun h => h.1 hta
            rw [Set.indicator_of_notMem h1, Set.indicator_of_mem hta, sub_self, zero_mul]
          · by_cases hts : t ∈ (⋃ b ∈ (↑s : Set (Fin (N + 1))), A b)ᶜ
            · have h1 : t ∈ (A a)ᶜ ∩ (⋃ b ∈ (↑s : Set (Fin (N + 1))), A b)ᶜ := ⟨hta, hts⟩
              rw [Set.indicator_of_mem h1, Set.indicator_of_notMem hta,
                Set.indicator_of_mem hts, sub_zero, mul_one]
            · have h1 : t ∉ (A a)ᶜ ∩ (⋃ b ∈ (↑s : Set (Fin (N + 1))), A b)ᶜ := fun h => hts h.2
              rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem hts, mul_zero]
      have hprod : (⟨indLp μ hUm.compl⟩ : LinftyAlg μ) =
          ∏ j ∈ Finset.univ.erase i, (1 - (⟨indLp μ (hAm j)⟩ : LinftyAlg μ)) := by
        rw [← hstep (Finset.univ.erase i)]
        apply LinftyAlg.ext_ae
        filter_upwards [coeFn_indLp μ hUm.compl,
          coeFn_indLp μ (MeasurableSet.biUnion (Finset.univ.erase i).countable_toSet fun j _ => hAm j).compl]
          with t ht1 ht2
        rw [ht1, ht2]
        have hset : Uᶜ = (⋃ b ∈ (↑(Finset.univ.erase i) : Set (Fin (N + 1))), A b)ᶜ := by
          congr 1; ext z; simp [U]
        rw [hset]
      have hUc1 : x i ⟨indLp μ hUm.compl⟩ = 1 := by
        rw [hprod, map_prod]
        refine Finset.prod_eq_one fun j hj => ?_
        rw [map_sub, map_one, hA0 j i (Finset.ne_of_mem_erase hj).symm, sub_zero]
      have hm := congrArg (fun a => x i a) (hind_compl hUm)
      rw [map_add, map_one, hUc1] at hm
      linear_combination hm
    rw [hind_diff (hAm i) hUm, map_mul, map_sub, map_one, hA1 i, hU0]; ring
  cases y with
  | coe s₀ =>
    have hmult : HasMultiplicityAtLeast μ s₀ (N + 1) := by
      refine ⟨E, hEm, hEd, fun i U hUopen hs₀U => ?_⟩
      obtain ⟨fR, hfR1, hfR2, hfR3, _⟩ :=
        exists_continuousMap_one_of_isCompact_subset_isOpen isCompact_singleton hUopen
          (Set.singleton_subset_iff.mpr hs₀U)
      have hfR_c0 : Filter.Tendsto fR (Filter.cocompact S) (nhds 0) :=
        tendsto_cocompact_of_compact_tsupport hfR2
      let f0 : C₀(S, ℂ) :=
        { toFun := fun s => (fR s : ℂ)
          continuous_toFun := Complex.continuous_ofReal.comp fR.continuous
          zero_at_infty' := by
            have h := (Complex.continuous_ofReal.tendsto 0).comp hfR_c0
            simpa [Function.comp_def] using h }
      let g : C(OnePoint S, ℂ) := c0ToOnePoint f0
      have hgs₀ : g s₀ = 1 := by
        have h1 : fR s₀ = 1 := hfR1 (Set.mem_singleton s₀)
        simp [g, f0, h1]
      have hmul_U : phiOnePoint μ g = phiOnePoint μ g * ⟨indLp μ hUopen.measurableSet⟩ := by
        apply LinftyAlg.ext_ae
        filter_upwards [coeFn_phiOnePoint μ g, LinftyAlg.coeFn_mul (phiOnePoint μ g) ⟨indLp μ hUopen.measurableSet⟩,
          coeFn_indLp μ hUopen.measurableSet] with t h1 h2 h3
        rw [h2, h1, h3]
        by_cases ht : t ∈ U
        · simp [ht]
        · have ht_not : t ∉ tsupport fR := fun h => ht (hfR3 h)
          have hf0 : fR t = 0 := image_eq_zero_of_notMem_tsupport ht_not
          simp [g, f0, hf0]
      have hxU : x i ⟨indLp μ hUopen.measurableSet⟩ = 1 := by
        have h1 := congrArg (fun a => x i a) hmul_U
        rw [map_mul, ← gelfandPi_apply_eval μ (x i) g, hx_fib i, hgs₀, one_mul] at h1
        exact h1.symm
      have hxEU : x i ⟨indLp μ ((hEm i).inter hUopen.measurableSet)⟩ = 1 := by
        rw [← hind_inter (hEm i) hUopen.measurableSet, map_mul, hEx i, hxU, mul_one]
      by_contra hle
      have h0 : μ (E i ∩ U) = 0 := nonpos_iff_eq_zero.mp (le_of_not_gt hle)
      rw [hind_eq_zero ((hEm i).inter hUopen.measurableSet) h0, map_zero] at hxEU
      exact zero_ne_one hxEU
    have hle : ((N + 1 : ℕ) : ℕ∞) ≤ N :=
      le_trans (le_sSup (s := {m : ℕ∞ | ∃ n : ℕ, m = n ∧ HasMultiplicityAtLeast μ s₀ n})
        ⟨N + 1, rfl, hmult⟩) (hS s₀)
    exact absurd (Nat.cast_le.mp hle) (Nat.not_succ_le_self N)
  | infty =>
    have hmult : HasInftyMultiplicityAtLeast μ (N + 1) := by
      refine ⟨E, hEm, hEd, fun i L hLc => ?_⟩
      obtain ⟨fR, hfR1, hfR2, _, _⟩ :=
        exists_continuousMap_one_of_isCompact_subset_isOpen hLc isOpen_univ (Set.subset_univ L)
      have hfR_c0 : Filter.Tendsto fR (Filter.cocompact S) (nhds 0) :=
        tendsto_cocompact_of_compact_tsupport hfR2
      let f0 : C₀(S, ℂ) :=
        { toFun := fun s => (fR s : ℂ)
          continuous_toFun := Complex.continuous_ofReal.comp fR.continuous
          zero_at_infty' := by
            have h := (Complex.continuous_ofReal.tendsto 0).comp hfR_c0
            simpa [Function.comp_def] using h }
      let g : C(OnePoint S, ℂ) := c0ToOnePoint f0
      have hL_mul : (⟨indLp μ hLc.measurableSet⟩ : LinftyAlg μ) =
          ⟨indLp μ hLc.measurableSet⟩ * phiOnePoint μ g := by
        apply LinftyAlg.ext_ae
        filter_upwards [coeFn_indLp μ hLc.measurableSet,
          LinftyAlg.coeFn_mul ⟨indLp μ hLc.measurableSet⟩ (phiOnePoint μ g),
          coeFn_phiOnePoint μ g] with t h1 h2 h3
        rw [h2, h1, h3]
        by_cases ht : t ∈ L
        · simp [ht, g, f0, hfR1 ht]
        · simp [ht]
      have hxL : x i ⟨indLp μ hLc.measurableSet⟩ = 0 := by
        have h1 := congrArg (fun a => x i a) hL_mul
        rw [map_mul, ← gelfandPi_apply_eval μ (x i) g, hx_fib i, c0ToOnePoint_infty, mul_zero] at h1
        exact h1
      have hxEL : x i ⟨indLp μ ((hEm i).diff hLc.measurableSet)⟩ = 1 := by
        rw [hind_diff (hEm i) hLc.measurableSet, map_mul, map_sub, map_one, hEx i, hxL]; ring
      by_contra hle
      have h0 : μ (E i \ L) = 0 := nonpos_iff_eq_zero.mp (le_of_not_gt hle)
      rw [hind_eq_zero ((hEm i).diff hLc.measurableSet) h0, map_zero] at hxEL
      exact zero_ne_one hxEL
    have hle : ((N + 1 : ℕ) : ℕ∞) ≤ N :=
      le_trans (le_sSup (s := {m : ℕ∞ | ∃ n : ℕ, m = n ∧ HasInftyMultiplicityAtLeast μ n})
        ⟨N + 1, rfl, hmult⟩) hInf
    exact absurd (Nat.cast_le.mp hle) (Nat.not_succ_le_self N)

end OnePointAndPi

end LinftyCStarAndGelfand

section DualRetractionAll

open scoped NNReal CompactlySupported

section RegularityHelpers

variable {X : Type*} [TopologicalSpace X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X]

lemma innerRegularCompactLTTop_add {μ ν : Measure X}
    [μ.InnerRegularCompactLTTop] [ν.InnerRegularCompactLTTop]
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    (μ + ν).InnerRegularCompactLTTop := by
  constructor
  intro s hs r hr
  have hfin : (μ + ν) s ≠ ⊤ := measure_ne_top _ _
  have hε_pos : 0 < (μ + ν) s - r := tsub_pos_of_lt hr
  have hδ_ne : ((μ + ν) s - r) / 2 ≠ 0 := (ENNReal.half_pos hε_pos.ne').ne'
  obtain ⟨K₁, hK₁s, hK₁c, hμ₁⟩ :=
    hs.1.exists_isCompact_sdiff_lt (measure_ne_top μ s) hδ_ne
  obtain ⟨K₂, hK₂s, hK₂c, hν₂⟩ :=
    hs.1.exists_isCompact_sdiff_lt (measure_ne_top ν s) hδ_ne
  refine ⟨K₁ ∪ K₂, Set.union_subset hK₁s hK₂s, hK₁c.union hK₂c, ?_⟩
  by_contra hle
  push Not at hle
  have hsub₁ : s \ (K₁ ∪ K₂) ⊆ s \ K₁ := Set.sdiff_subset_sdiff_right Set.subset_union_left
  have hsub₂ : s \ (K₁ ∪ K₂) ⊆ s \ K₂ := Set.sdiff_subset_sdiff_right Set.subset_union_right
  have hdiff : (μ + ν) (s \ (K₁ ∪ K₂)) < (μ + ν) s - r := by
    calc (μ + ν) (s \ (K₁ ∪ K₂))
        = μ (s \ (K₁ ∪ K₂)) + ν (s \ (K₁ ∪ K₂)) := rfl
      _ ≤ μ (s \ K₁) + ν (s \ K₂) := add_le_add (measure_mono hsub₁) (measure_mono hsub₂)
      _ < ((μ + ν) s - r) / 2 + ((μ + ν) s - r) / 2 := ENNReal.add_lt_add hμ₁ hν₂
      _ = (μ + ν) s - r := ENNReal.add_halves _
  have hcov : s ⊆ (K₁ ∪ K₂) ∪ (s \ (K₁ ∪ K₂)) := fun x hx => by
    by_cases h : x ∈ K₁ ∪ K₂
    · exact Or.inl h
    · exact Or.inr ⟨hx, h⟩
  have hlt : (μ + ν) s < (μ + ν) s := by
    calc (μ + ν) s ≤ (μ + ν) ((K₁ ∪ K₂) ∪ (s \ (K₁ ∪ K₂))) := measure_mono hcov
      _ ≤ (μ + ν) (K₁ ∪ K₂) + (μ + ν) (s \ (K₁ ∪ K₂)) := measure_union_le _ _
      _ < r + ((μ + ν) s - r) :=
          ENNReal.add_lt_add_of_le_of_lt (measure_ne_top _ _) hle hdiff
      _ = (μ + ν) s := add_tsub_cancel_of_le hr.le
  exact lt_irrefl _ hlt

lemma regular_add {μ ν : Measure X} [μ.Regular] [ν.Regular]
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    (μ + ν).Regular := by
  have : (μ + ν).InnerRegularCompactLTTop := innerRegularCompactLTTop_add
  infer_instance

lemma innerRegularCompactLTTop_withDensity {ρ : Measure X} [ρ.Regular] [IsFiniteMeasure ρ]
    {f : X → ℝ≥0∞} [IsFiniteMeasure (ρ.withDensity f)] :
    (ρ.withDensity f).InnerRegularCompactLTTop := by
  constructor
  intro s hs r hr
  have hstep : ∀ n : ℕ, ∃ C : Set X, C ⊆ s ∧ IsCompact C ∧ ρ (s \ C) < (1 : ℝ≥0∞) / (n + 1 : ℕ) := by
    intro n
    have hpos : (1 : ℝ≥0∞) / (n + 1 : ℕ) ≠ 0 := by
      rw [one_div, ENNReal.inv_ne_zero]
      exact ENNReal.natCast_ne_top _
    exact hs.1.exists_isCompact_sdiff_lt (measure_ne_top ρ s) hpos
  choose C hCs hCc hCρ using hstep
  let K : ℕ → Set X := fun n => ⋃ k ≤ n, C k
  have hKs : ∀ n, K n ⊆ s := fun n => Set.iUnion₂_subset fun k _ => hCs k
  have hKc : ∀ n, IsCompact (K n) := fun n =>
    (Set.finite_le_nat n).isCompact_biUnion fun k _ => hCc k
  have hKmono : Monotone K := fun m n hmn =>
    Set.biUnion_subset_biUnion_left fun k hk => le_trans hk hmn
  let U : Set X := ⋃ n, K n
  have hUs : U ⊆ s := Set.iUnion_subset hKs
  have hρ_diff : ρ (s \ U) = 0 := by
    refine le_antisymm ?_ zero_le
    have hle : ∀ n : ℕ, ρ (s \ U) ≤ (1 : ℝ≥0∞) / (n + 1 : ℕ) := fun n => by
      have hsub : s \ U ⊆ s \ C n := Set.sdiff_subset_sdiff_right fun x hx =>
        Set.mem_iUnion.mpr ⟨n, Set.mem_biUnion (le_refl n) hx⟩
      exact (measure_mono hsub).trans (hCρ n).le
    have htend : Filter.Tendsto (fun n : ℕ => (1 : ℝ≥0∞) / (n + 1 : ℕ)) Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) Filter.atTop (nhds 0) :=
        ENNReal.tendsto_inv_nat_nhds_zero.comp (Filter.tendsto_add_atTop_nat 1)
      simpa [one_div] using h1
    exact ge_of_tendsto' htend hle
  have hwd_diff : (ρ.withDensity f) (s \ U) = 0 :=
    withDensity_absolutelyContinuous ρ f hρ_diff
  have hwd_eq : (ρ.withDensity f) s = (ρ.withDensity f) U := by
    apply le_antisymm
    · have hcov : s ⊆ U ∪ (s \ U) := fun x hx => by
        by_cases h : x ∈ U
        · exact Or.inl h
        · exact Or.inr ⟨hx, h⟩
      calc (ρ.withDensity f) s ≤ (ρ.withDensity f) (U ∪ (s \ U)) := measure_mono hcov
        _ ≤ (ρ.withDensity f) U + (ρ.withDensity f) (s \ U) := measure_union_le _ _
        _ = (ρ.withDensity f) U := by rw [hwd_diff, add_zero]
    · exact measure_mono hUs
  rw [hwd_eq, hKmono.measure_iUnion] at hr
  obtain ⟨n, hn⟩ := lt_iSup_iff.mp hr
  exact ⟨K n, hKs n, hKc n, hn⟩

lemma regular_withDensity {ρ : Measure X} [ρ.Regular] [IsFiniteMeasure ρ]
    {f : X → ℝ≥0∞} [IsFiniteMeasure (ρ.withDensity f)] :
    (ρ.withDensity f).Regular := by
  have : (ρ.withDensity f).InnerRegularCompactLTTop := innerRegularCompactLTTop_withDensity
  infer_instance

lemma regular_of_absolutelyContinuous {μ ρ : Measure X} [ρ.Regular]
    [IsFiniteMeasure ρ] [IsFiniteMeasure μ] (h : μ ≪ ρ) :
    μ.Regular := by
  rw [← Measure.withDensity_rnDeriv_eq μ ρ h]
  have : IsFiniteMeasure (ρ.withDensity (μ.rnDeriv ρ)) := by
    rw [Measure.withDensity_rnDeriv_eq μ ρ h]; infer_instance
  exact regular_withDensity

lemma regular_of_le {μ ρ : Measure X} [ρ.Regular] [IsFiniteMeasure ρ] (h : μ ≤ ρ) :
    μ.Regular := by
  have : IsFiniteMeasure μ := isFiniteMeasure_of_le ρ h
  exact regular_of_absolutelyContinuous h.absolutelyContinuous

lemma regular_singularPart {μ ν : Measure X} [μ.Regular] [IsFiniteMeasure μ] :
    (μ.singularPart ν).Regular :=
  regular_of_le (Measure.singularPart_le μ ν)

omit [T2Space X] in
lemma regular_map_of_continuous {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {μ : Measure X} [μ.Regular] [IsFiniteMeasure μ] {f : X → Y} (hf : Continuous f) :
    (μ.map f).Regular := by
  have : (μ.map f).InnerRegularCompactLTTop := Measure.InnerRegularCompactLTTop.map_of_continuous hf
  have : IsFiniteMeasure (μ.map f) := Measure.isFiniteMeasure_map μ f
  infer_instance

lemma measure_le_of_nonneg_integral_le [CompactSpace X] {μ ν : Measure X} [μ.Regular] [ν.Regular]
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ f : C(X, ℝ), (∀ x, 0 ≤ f x) → ∫ x, f x ∂μ ≤ ∫ x, f x ∂ν) :
    μ ≤ ν := by
  have hcomp : ∀ K : Set X, IsCompact K → μ K ≤ ν K := by
    intro K hK
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    obtain ⟨V, hKV, hVo, hνV⟩ :=
      Set.exists_isOpen_le_add K ν (ne_of_gt (ENNReal.coe_lt_coe.mpr hε))
    obtain ⟨f, hfK, _, hfV, hf01⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen hK hVo hKV
    have hf_nonneg : ∀ x, 0 ≤ f x := fun x => (hf01 x).1
    have hf_int_μ : Integrable f μ := f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hf_int_ν : Integrable f ν := f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hK_le : μ.real K ≤ ∫ x, f x ∂μ := by
      rw [← integral_indicator_one hK.measurableSet]
      refine integral_mono ?_ hf_int_μ fun x => ?_
      · exact (integrableOn_const (hs := measure_ne_top μ K)).integrable_indicator hK.measurableSet
      · by_cases hx : x ∈ K
        · simp [hx, hfK hx]
        · simp [hx, hf_nonneg x]
    have hV_ge : ∫ x, f x ∂ν ≤ ν.real V := by
      rw [← integral_indicator_one hVo.measurableSet]
      refine integral_mono hf_int_ν ?_ fun x => ?_
      · exact (integrableOn_const (hs := measure_ne_top ν V)).integrable_indicator hVo.measurableSet
      · by_cases hx : x ∈ tsupport f
        · simp [hfV hx, (hf01 x).2]
        · simp [image_eq_zero_of_notMem_tsupport hx, Set.indicator_nonneg]
    have hreal : μ.real K ≤ ν.real V := (hK_le.trans (h f hf_nonneg)).trans hV_ge
    have hμK_le_νV : μ K ≤ ν V := by
      rwa [measureReal_def, measureReal_def,
        ENNReal.toReal_le_toReal (measure_ne_top μ K) (measure_ne_top ν V)] at hreal
    exact hμK_le_νV.trans hνV
  refine Measure.le_iff.mpr fun A hA => ?_
  rw [hA.measure_eq_iSup_isCompact_of_ne_top (measure_ne_top μ A)]
  refine iSup₂_le fun K hKA => iSup_le fun hKc => ?_
  exact (hcomp K hKc).trans (measure_mono hKA)

omit [TopologicalSpace X] [T2Space X] [BorelSpace X] in
lemma eq_of_le_of_univ_eq {μ ν : Measure X} [IsFiniteMeasure ν]
    (hle : μ ≤ ν) (huniv : μ Set.univ = ν Set.univ) : μ = ν := by
  ext s hs
  apply le_antisymm (hle s)
  by_contra hlt
  push Not at hlt
  have h1 : μ s + μ sᶜ = μ Set.univ := by
    rw [← measure_union disjoint_compl_right hs.compl, Set.union_compl_self]
  have h2 : ν s + ν sᶜ = ν Set.univ := by
    rw [← measure_union disjoint_compl_right hs.compl, Set.union_compl_self]
  have hlt2 : μ s + μ sᶜ < ν s + ν sᶜ :=
    ENNReal.add_lt_add_of_lt_of_le (ne_top_of_le_ne_top (measure_ne_top ν sᶜ) (hle sᶜ)) hlt (hle sᶜ)
  rw [h1, h2, huniv] at hlt2
  exact lt_irrefl _ hlt2

end RegularityHelpers

section TotalVariationAndDensity

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

noncomputable def tvSet (Λ : C(X, ℂ) →L[ℂ] ℂ) (f : C(X, ℝ)) : Set ℝ :=
  { r : ℝ | ∃ g : C(X, ℂ), (∀ x, ‖g x‖ ≤ f x) ∧ r = ‖Λ g‖ }

noncomputable def tvVal (Λ : C(X, ℂ) →L[ℂ] ℂ) (f : C(X, ℝ)) : ℝ :=
  sSup (tvSet Λ f)

omit [CompactSpace X] in
lemma tvSet_nonempty (Λ : C(X, ℂ) →L[ℂ] ℂ) {f : C(X, ℝ)} (hf : ∀ x, 0 ≤ f x) :
    (tvSet Λ f).Nonempty :=
  ⟨0, 0, fun x => by simpa using hf x, by simp⟩

lemma tvSet_bddAbove (Λ : C(X, ℂ) →L[ℂ] ℂ) (f : C(X, ℝ)) :
    BddAbove (tvSet Λ f) := by
  refine ⟨‖Λ‖ * ‖f‖, ?_⟩
  rintro r ⟨g, hg, rfl⟩
  have hgn : ‖g‖ ≤ ‖f‖ := by
    rw [ContinuousMap.norm_le _ (norm_nonneg f)]
    intro x
    exact (hg x).trans ((le_abs_self (f x)).trans (ContinuousMap.norm_coe_le_norm f x))
  exact (Λ.le_opNorm g).trans (mul_le_mul_of_nonneg_left hgn (norm_nonneg Λ))

lemma tvVal_nonneg (Λ : C(X, ℂ) →L[ℂ] ℂ) {f : C(X, ℝ)} (hf : ∀ x, 0 ≤ f x) :
    0 ≤ tvVal Λ f :=
  le_csSup (tvSet_bddAbove Λ f) ⟨0, fun x => by simpa using hf x, by simp⟩

lemma norm_apply_le_tvVal (Λ : C(X, ℂ) →L[ℂ] ℂ) {f : C(X, ℝ)} {g : C(X, ℂ)}
    (hg : ∀ x, ‖g x‖ ≤ f x) :
    ‖Λ g‖ ≤ tvVal Λ f :=
  le_csSup (tvSet_bddAbove Λ f) ⟨g, hg, rfl⟩

lemma tvVal_le_mul_norm (Λ : C(X, ℂ) →L[ℂ] ℂ) {f : C(X, ℝ)} (hf : ∀ x, 0 ≤ f x) :
    tvVal Λ f ≤ ‖Λ‖ * ‖f‖ := by
  refine csSup_le (tvSet_nonempty Λ hf) ?_
  rintro r ⟨g, hg, rfl⟩
  have hgn : ‖g‖ ≤ ‖f‖ := by
    rw [ContinuousMap.norm_le _ (norm_nonneg f)]
    intro x
    exact (hg x).trans ((le_abs_self (f x)).trans (ContinuousMap.norm_coe_le_norm f x))
  exact (Λ.le_opNorm g).trans (mul_le_mul_of_nonneg_left hgn (norm_nonneg Λ))

lemma tvVal_one (Λ : C(X, ℂ) →L[ℂ] ℂ) : tvVal Λ 1 = ‖Λ‖ := by
  apply le_antisymm
  · refine csSup_le (tvSet_nonempty Λ (fun _ => zero_le_one)) ?_
    rintro r ⟨g, hg, rfl⟩
    have hgn : ‖g‖ ≤ 1 := by
      rw [ContinuousMap.norm_le _ zero_le_one]
      exact hg
    exact (Λ.le_opNorm g).trans (by simpa using mul_le_mul_of_nonneg_left hgn (norm_nonneg Λ))
  · refine ContinuousLinearMap.opNorm_le_bound Λ (tvVal_nonneg Λ (fun _ => zero_le_one)) fun g => ?_
    by_cases hg0 : ‖g‖ = 0
    · rw [norm_eq_zero.mp hg0, map_zero, norm_zero, norm_zero, mul_zero]
    · have hpos : 0 < ‖g‖ := lt_of_le_of_ne (norm_nonneg g) (Ne.symm hg0)
      let g' : C(X, ℂ) := ((‖g‖⁻¹ : ℝ) : ℂ) • g
      have hg' : ∀ x, ‖g' x‖ ≤ (1 : C(X, ℝ)) x := fun x => by
        change ‖((‖g‖⁻¹ : ℝ) : ℂ) * g x‖ ≤ 1
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg g))]
        exact (inv_mul_le_one₀ hpos).mpr (ContinuousMap.norm_coe_le_norm g x)
      have h1 : ‖Λ g'‖ ≤ tvVal Λ 1 := norm_apply_le_tvVal Λ hg'
      have h2 : ‖Λ g'‖ = ‖g‖⁻¹ * ‖Λ g‖ := by
        dsimp only [g']
        rw [map_smul, norm_smul, Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg g))]
      rw [h2, inv_mul_le_iff₀ hpos] at h1
      linarith

lemma tvVal_smul (Λ : C(X, ℂ) →L[ℂ] ℂ) {c : ℝ} (hc : 0 ≤ c) {f : C(X, ℝ)} (hf : ∀ x, 0 ≤ f x) :
    tvVal Λ (c • f) = c * tvVal Λ f := by
  rcases eq_or_lt_of_le hc with rfl | hpos
  · simp only [zero_smul, zero_mul]
    apply le_antisymm
    · refine csSup_le (tvSet_nonempty Λ (fun _ => le_rfl)) ?_
      rintro r ⟨g, hg, rfl⟩
      have hg0 : g = 0 := by
        ext x
        have hx : ‖g x‖ ≤ 0 := hg x
        exact norm_eq_zero.mp (le_antisymm hx (norm_nonneg _))
      simp [hg0]
    · exact tvVal_nonneg Λ (fun _ => le_rfl)
  · apply le_antisymm
    · refine csSup_le (tvSet_nonempty Λ (fun x => mul_nonneg hpos.le (hf x))) ?_
      rintro r ⟨g, hg, rfl⟩
      let g' : C(X, ℂ) := ((c⁻¹ : ℝ) : ℂ) • g
      have hg' : ∀ x, ‖g' x‖ ≤ f x := fun x => by
        change ‖((c⁻¹ : ℝ) : ℂ) * g x‖ ≤ f x
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
        calc c⁻¹ * ‖g x‖ ≤ c⁻¹ * (c * f x) :=
              mul_le_mul_of_nonneg_left (hg x) (inv_nonneg.mpr hpos.le)
          _ = f x := by field_simp [hpos.ne']
      have h1 : ‖Λ g'‖ ≤ tvVal Λ f := norm_apply_le_tvVal Λ hg'
      have h2 : ‖Λ g'‖ = c⁻¹ * ‖Λ g‖ := by
        dsimp only [g']
        rw [map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
      rw [h2, inv_mul_le_iff₀ hpos] at h1
      exact h1
    · rw [mul_comm, ← le_div_iff₀ hpos, div_eq_inv_mul]
      refine csSup_le (tvSet_nonempty Λ hf) ?_
      rintro r ⟨g, hg, rfl⟩
      let g' : C(X, ℂ) := (c : ℂ) • g
      have hg' : ∀ x, ‖g' x‖ ≤ (c • f) x := fun x => by
        change ‖(c : ℂ) * g x‖ ≤ c * f x
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos.le]
        exact mul_le_mul_of_nonneg_left (hg x) hpos.le
      have h1 : ‖Λ g'‖ ≤ tvVal Λ (c • f) := norm_apply_le_tvVal Λ hg'
      have h2 : ‖Λ g'‖ = c * ‖Λ g‖ := by
        dsimp only [g']
        rw [map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hpos.le]
      rw [h2] at h1
      rw [le_inv_mul_iff₀ hpos]
      exact h1

lemma tvVal_add (Λ : C(X, ℂ) →L[ℂ] ℂ) {f₁ f₂ : C(X, ℝ)}
    (hf₁ : ∀ x, 0 ≤ f₁ x) (hf₂ : ∀ x, 0 ≤ f₂ x) :
    tvVal Λ (f₁ + f₂) = tvVal Λ f₁ + tvVal Λ f₂ := by
  apply le_antisymm
  · refine csSup_le (tvSet_nonempty Λ (fun x => add_nonneg (hf₁ x) (hf₂ x))) ?_
    rintro r ⟨g, hg, rfl⟩
    refine le_of_forall_pos_le_add fun ε hε => ?_
    let δ : ℝ := ε / (‖Λ‖ + 1)
    have hδ : 0 < δ := div_pos hε (by positivity)
    have hdenom_pos : ∀ x, 0 < f₁ x + f₂ x + δ := fun x => by
      have := hf₁ x; have := hf₂ x; linarith
    have hdenom_ne : ∀ x, f₁ x + f₂ x + δ ≠ 0 := fun x => (hdenom_pos x).ne'
    let g₁ : C(X, ℂ) :=
      ⟨fun x => ((f₁ x / (f₁ x + f₂ x + δ) : ℝ) : ℂ) * g x, by
        refine (Complex.continuous_ofReal.comp ?_).mul g.continuous
        exact f₁.continuous.div ((f₁.continuous.add f₂.continuous).add continuous_const) hdenom_ne⟩
    let g₂ : C(X, ℂ) :=
      ⟨fun x => ((f₂ x / (f₁ x + f₂ x + δ) : ℝ) : ℂ) * g x, by
        refine (Complex.continuous_ofReal.comp ?_).mul g.continuous
        exact f₂.continuous.div ((f₁.continuous.add f₂.continuous).add continuous_const) hdenom_ne⟩
    have hg₁ : ∀ x, ‖g₁ x‖ ≤ f₁ x := fun x => by
      change ‖((f₁ x / (f₁ x + f₂ x + δ) : ℝ) : ℂ) * g x‖ ≤ f₁ x
      have hfrac_nn : 0 ≤ f₁ x / (f₁ x + f₂ x + δ) := div_nonneg (hf₁ x) (hdenom_pos x).le
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hfrac_nn]
      calc (f₁ x / (f₁ x + f₂ x + δ)) * ‖g x‖
          ≤ (f₁ x / (f₁ x + f₂ x + δ)) * (f₁ x + f₂ x) :=
            mul_le_mul_of_nonneg_left (hg x) hfrac_nn
        _ = f₁ x * ((f₁ x + f₂ x) / (f₁ x + f₂ x + δ)) := by ring
        _ ≤ f₁ x * 1 := mul_le_mul_of_nonneg_left
            ((div_le_one (hdenom_pos x)).mpr (by linarith)) (hf₁ x)
        _ = f₁ x := mul_one _
    have hg₂ : ∀ x, ‖g₂ x‖ ≤ f₂ x := fun x => by
      change ‖((f₂ x / (f₁ x + f₂ x + δ) : ℝ) : ℂ) * g x‖ ≤ f₂ x
      have hfrac_nn : 0 ≤ f₂ x / (f₁ x + f₂ x + δ) := div_nonneg (hf₂ x) (hdenom_pos x).le
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hfrac_nn]
      calc (f₂ x / (f₁ x + f₂ x + δ)) * ‖g x‖
          ≤ (f₂ x / (f₁ x + f₂ x + δ)) * (f₁ x + f₂ x) :=
            mul_le_mul_of_nonneg_left (hg x) hfrac_nn
        _ = f₂ x * ((f₁ x + f₂ x) / (f₁ x + f₂ x + δ)) := by ring
        _ ≤ f₂ x * 1 := mul_le_mul_of_nonneg_left
            ((div_le_one (hdenom_pos x)).mpr (by linarith)) (hf₂ x)
        _ = f₂ x := mul_one _
    have hrem : ‖g - (g₁ + g₂)‖ ≤ δ := by
      rw [ContinuousMap.norm_le _ hδ.le]
      intro x
      have hdiff : (g - (g₁ + g₂)) x = ((δ / (f₁ x + f₂ x + δ) : ℝ) : ℂ) * g x := by
        change g x - (((f₁ x / (f₁ x + f₂ x + δ) : ℝ) : ℂ) * g x +
            ((f₂ x / (f₁ x + f₂ x + δ) : ℝ) : ℂ) * g x) = _
        have hsum : (1 : ℝ) - f₁ x / (f₁ x + f₂ x + δ) - f₂ x / (f₁ x + f₂ x + δ) =
            δ / (f₁ x + f₂ x + δ) := by
          field_simp [hdenom_ne x]
          ring
        have hsumC : (1 : ℂ) - ((f₁ x / (f₁ x + f₂ x + δ) : ℝ) : ℂ) -
            ((f₂ x / (f₁ x + f₂ x + δ) : ℝ) : ℂ) = ((δ / (f₁ x + f₂ x + δ) : ℝ) : ℂ) := by
          exact_mod_cast hsum
        calc g x - (((f₁ x / (f₁ x + f₂ x + δ) : ℝ) : ℂ) * g x +
              ((f₂ x / (f₁ x + f₂ x + δ) : ℝ) : ℂ) * g x)
            = ((1 : ℂ) - ((f₁ x / (f₁ x + f₂ x + δ) : ℝ) : ℂ) -
              ((f₂ x / (f₁ x + f₂ x + δ) : ℝ) : ℂ)) * g x := by ring
          _ = ((δ / (f₁ x + f₂ x + δ) : ℝ) : ℂ) * g x := by rw [hsumC]
      rw [hdiff, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg hδ.le (hdenom_pos x).le)]
      calc (δ / (f₁ x + f₂ x + δ)) * ‖g x‖
          ≤ (δ / (f₁ x + f₂ x + δ)) * (f₁ x + f₂ x) :=
            mul_le_mul_of_nonneg_left (hg x) (div_nonneg hδ.le (hdenom_pos x).le)
        _ = δ * ((f₁ x + f₂ x) / (f₁ x + f₂ x + δ)) := by ring
        _ ≤ δ * 1 := mul_le_mul_of_nonneg_left
            ((div_le_one (hdenom_pos x)).mpr (by linarith)) hδ.le
        _ = δ := mul_one _
    have hsplit : Λ g = Λ g₁ + Λ g₂ + Λ (g - (g₁ + g₂)) := by
      rw [map_sub, map_add]; ring
    calc ‖Λ g‖ = ‖Λ g₁ + Λ g₂ + Λ (g - (g₁ + g₂))‖ := by rw [hsplit]
      _ ≤ ‖Λ g₁ + Λ g₂‖ + ‖Λ (g - (g₁ + g₂))‖ := norm_add_le _ _
      _ ≤ ‖Λ g₁‖ + ‖Λ g₂‖ + ‖Λ‖ * ‖g - (g₁ + g₂)‖ :=
          add_le_add (norm_add_le _ _) (Λ.le_opNorm _)
      _ ≤ tvVal Λ f₁ + tvVal Λ f₂ + ‖Λ‖ * δ :=
          add_le_add (add_le_add (norm_apply_le_tvVal Λ hg₁) (norm_apply_le_tvVal Λ hg₂))
            (mul_le_mul_of_nonneg_left hrem (norm_nonneg Λ))
      _ ≤ tvVal Λ f₁ + tvVal Λ f₂ + ε := by
          have h1 : ‖Λ‖ * δ ≤ ε := by
            dsimp only [δ]
            have hpos1 : (0 : ℝ) < ‖Λ‖ + 1 := by positivity
            rw [mul_div_assoc', div_le_iff₀ hpos1]
            nlinarith [norm_nonneg Λ]
          linarith
  · have hpair : ∀ g₁ g₂ : C(X, ℂ), (∀ x, ‖g₁ x‖ ≤ f₁ x) → (∀ x, ‖g₂ x‖ ≤ f₂ x) →
        ‖Λ g₁‖ + ‖Λ g₂‖ ≤ tvVal Λ (f₁ + f₂) := by
      intro g₁ g₂ hg₁ hg₂
      let unitPhase : ℂ → ℂ := fun z => if z = 0 then 1 else star z / (‖z‖ : ℂ)
      have hunit_norm : ∀ z : ℂ, ‖unitPhase z‖ = 1 := fun z => by
        dsimp only [unitPhase]
        split_ifs with hz
        · simp
        · rw [norm_div, norm_star, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
            div_self (norm_ne_zero_iff.mpr hz)]
      have hunit_mul : ∀ z : ℂ, unitPhase z * z = (‖z‖ : ℂ) := fun z => by
        dsimp only [unitPhase]
        split_ifs with hz
        · simp [hz]
        · have hnz : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
          rw [div_mul_eq_mul_div, Complex.star_def, Complex.conj_mul', div_eq_iff hnz]
          ring
      let u₁ : ℂ := unitPhase (Λ g₁)
      let u₂ : ℂ := unitPhase (Λ g₂)
      let g : C(X, ℂ) := u₁ • g₁ + u₂ • g₂
      have hg : ∀ x, ‖g x‖ ≤ (f₁ + f₂) x := fun x => by
        change ‖u₁ * g₁ x + u₂ * g₂ x‖ ≤ f₁ x + f₂ x
        calc ‖u₁ * g₁ x + u₂ * g₂ x‖ ≤ ‖u₁ * g₁ x‖ + ‖u₂ * g₂ x‖ := norm_add_le _ _
          _ = ‖u₁‖ * ‖g₁ x‖ + ‖u₂‖ * ‖g₂ x‖ := by rw [norm_mul, norm_mul]
          _ = ‖g₁ x‖ + ‖g₂ x‖ := by rw [hunit_norm, hunit_norm, one_mul, one_mul]
          _ ≤ f₁ x + f₂ x := add_le_add (hg₁ x) (hg₂ x)
      have hΛg : ‖Λ g‖ = ‖Λ g₁‖ + ‖Λ g₂‖ := by
        have hval : Λ g = ((‖Λ g₁‖ + ‖Λ g₂‖ : ℝ) : ℂ) := by
          dsimp only [g, u₁, u₂]
          rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hunit_mul, hunit_mul]
          push_cast; rfl
        rw [hval, Complex.norm_real,
          Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      rw [← hΛg]
      exact norm_apply_le_tvVal Λ hg
    have h1 : ∀ g₁ : C(X, ℂ), (∀ x, ‖g₁ x‖ ≤ f₁ x) →
        ‖Λ g₁‖ + tvVal Λ f₂ ≤ tvVal Λ (f₁ + f₂) := by
      intro g₁ hg₁
      have h2 : tvVal Λ f₂ ≤ tvVal Λ (f₁ + f₂) - ‖Λ g₁‖ := by
        refine csSup_le (tvSet_nonempty Λ hf₂) ?_
        rintro r ⟨g₂, hg₂, rfl⟩
        linarith [hpair g₁ g₂ hg₁ hg₂]
      linarith
    have h3 : tvVal Λ f₁ ≤ tvVal Λ (f₁ + f₂) - tvVal Λ f₂ := by
      refine csSup_le (tvSet_nonempty Λ hf₁) ?_
      rintro r ⟨g₁, hg₁, rfl⟩
      linarith [h1 g₁ hg₁]
    linarith

noncomputable def posPartC (f : C(X, ℝ)) : C(X, ℝ) :=
  ⟨fun x => max (f x) 0, f.continuous.max continuous_const⟩

noncomputable def negPartC (f : C(X, ℝ)) : C(X, ℝ) :=
  ⟨fun x => max (-f x) 0, f.continuous.neg.max continuous_const⟩

omit [CompactSpace X] in
lemma posPartC_nonneg (f : C(X, ℝ)) (x : X) : 0 ≤ posPartC f x := le_max_right _ _
omit [CompactSpace X] in
lemma negPartC_nonneg (f : C(X, ℝ)) (x : X) : 0 ≤ negPartC f x := le_max_right _ _

omit [CompactSpace X] in
lemma posPartC_sub_negPartC (f : C(X, ℝ)) : posPartC f - negPartC f = f := by
  ext x
  change max (f x) 0 - max (-f x) 0 = f x
  rcases le_total 0 (f x) with h | h
  · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
  · rw [max_eq_right h, max_eq_left (by linarith), zero_sub, neg_neg]

lemma tvVal_sub_eq_of_sub_eq (Λ : C(X, ℂ) →L[ℂ] ℂ) {a b c d : C(X, ℝ)}
    (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x) (hc : ∀ x, 0 ≤ c x) (hd : ∀ x, 0 ≤ d x)
    (heq : a - b = c - d) :
    tvVal Λ a - tvVal Λ b = tvVal Λ c - tvVal Λ d := by
  have hsum : a + d = c + b := by
    ext x
    have hx := congrArg (fun f : C(X, ℝ) => f x) heq
    change a x - b x = c x - d x at hx
    change a x + d x = c x + b x
    linarith
  have htv := congrArg (tvVal Λ) hsum
  rw [tvVal_add Λ ha hd, tvVal_add Λ hc hb] at htv
  linarith

noncomputable def tvLin (Λ : C(X, ℂ) →L[ℂ] ℂ) (f : C(X, ℝ)) : ℝ :=
  tvVal Λ (posPartC f) - tvVal Λ (negPartC f)

lemma tvLin_of_nonneg (Λ : C(X, ℂ) →L[ℂ] ℂ) {f : C(X, ℝ)} (hf : ∀ x, 0 ≤ f x) :
    tvLin Λ f = tvVal Λ f := by
  have heq : posPartC f - negPartC f = f - 0 := by rw [posPartC_sub_negPartC, sub_zero]
  have h := tvVal_sub_eq_of_sub_eq Λ (posPartC_nonneg f) (negPartC_nonneg f) hf
    (fun _ => (le_rfl : (0 : ℝ) ≤ (0 : C(X, ℝ)) _)) heq
  have h0 : tvVal Λ 0 = 0 := by
    have := tvVal_smul Λ (c := 0) le_rfl (f := 0) (fun _ => le_rfl)
    simpa using this
  dsimp only [tvLin]; rw [h, h0, sub_zero]

lemma tvLin_add (Λ : C(X, ℂ) →L[ℂ] ℂ) (f g : C(X, ℝ)) :
    tvLin Λ (f + g) = tvLin Λ f + tvLin Λ g := by
  have heq : posPartC (f + g) - negPartC (f + g) =
      (posPartC f + posPartC g) - (negPartC f + negPartC g) := by
    rw [posPartC_sub_negPartC]
    ext x
    have hf := congrArg (fun h : C(X, ℝ) => h x) (posPartC_sub_negPartC f)
    have hg := congrArg (fun h : C(X, ℝ) => h x) (posPartC_sub_negPartC g)
    change posPartC f x - negPartC f x = f x at hf
    change posPartC g x - negPartC g x = g x at hg
    change f x + g x = (posPartC f x + posPartC g x) - (negPartC f x + negPartC g x)
    linarith
  have h := tvVal_sub_eq_of_sub_eq Λ (posPartC_nonneg _) (negPartC_nonneg _)
    (fun x => add_nonneg (posPartC_nonneg f x) (posPartC_nonneg g x))
    (fun x => add_nonneg (negPartC_nonneg f x) (negPartC_nonneg g x)) heq
  dsimp only [tvLin]
  rw [h, tvVal_add Λ (posPartC_nonneg f) (posPartC_nonneg g),
    tvVal_add Λ (negPartC_nonneg f) (negPartC_nonneg g)]
  ring

lemma tvLin_smul (Λ : C(X, ℂ) →L[ℂ] ℂ) (c : ℝ) (f : C(X, ℝ)) :
    tvLin Λ (c • f) = c * tvLin Λ f := by
  rcases le_total 0 c with hc | hc
  · have heq : posPartC (c • f) - negPartC (c • f) = (c • posPartC f) - (c • negPartC f) := by
      rw [posPartC_sub_negPartC, ← smul_sub, posPartC_sub_negPartC]
    have h := tvVal_sub_eq_of_sub_eq Λ (posPartC_nonneg _) (negPartC_nonneg _)
      (fun x => mul_nonneg hc (posPartC_nonneg f x))
      (fun x => mul_nonneg hc (negPartC_nonneg f x)) heq
    dsimp only [tvLin]
    rw [h, tvVal_smul Λ hc (posPartC_nonneg f), tvVal_smul Λ hc (negPartC_nonneg f)]
    ring
  · have hnc : 0 ≤ -c := neg_nonneg.mpr hc
    have heq : posPartC (c • f) - negPartC (c • f) = ((-c) • negPartC f) - ((-c) • posPartC f) := by
      rw [posPartC_sub_negPartC, ← smul_sub, neg_smul]
      ext x
      have hf := congrArg (fun h : C(X, ℝ) => h x) (posPartC_sub_negPartC f)
      change posPartC f x - negPartC f x = f x at hf
      change c * f x = -(c * (negPartC f x - posPartC f x))
      linear_combination -c * hf
    have h := tvVal_sub_eq_of_sub_eq Λ (posPartC_nonneg _) (negPartC_nonneg _)
      (fun x => mul_nonneg hnc (negPartC_nonneg f x))
      (fun x => mul_nonneg hnc (posPartC_nonneg f x)) heq
    dsimp only [tvLin]
    rw [h, tvVal_smul Λ hnc (negPartC_nonneg f), tvVal_smul Λ hnc (posPartC_nonneg f)]
    ring

lemma tvLin_mono (Λ : C(X, ℂ) →L[ℂ] ℂ) {f g : C(X, ℝ)} (hfg : f ≤ g) :
    tvLin Λ f ≤ tvLin Λ g := by
  have hdiff : ∀ x, 0 ≤ (g - f) x := fun x => sub_nonneg.mpr (hfg x)
  have h1 : tvLin Λ (g - f) = tvLin Λ g - tvLin Λ f := by
    rw [sub_eq_add_neg, tvLin_add, ← neg_one_smul ℝ f, tvLin_smul]; ring
  have h2 : 0 ≤ tvLin Λ (g - f) := by
    rw [tvLin_of_nonneg Λ hdiff]; exact tvVal_nonneg Λ hdiff
  linarith

noncomputable def tvFunctional (Λ : C(X, ℂ) →L[ℂ] ℂ) : C_c(X, ℝ) →ₚ[ℝ] ℝ where
  toFun f := tvLin Λ f.toContinuousMap
  map_add' f g := tvLin_add Λ f.toContinuousMap g.toContinuousMap
  map_smul' c f := tvLin_smul Λ c f.toContinuousMap
  monotone' _ _ hfg := tvLin_mono Λ hfg

variable [T2Space X] [MeasurableSpace X] [BorelSpace X]

noncomputable def tvMeasure (Λ : C(X, ℂ) →L[ℂ] ℂ) : Measure X :=
  RealRMK.rieszMeasure (tvFunctional Λ)

instance tvMeasure_regular (Λ : C(X, ℂ) →L[ℂ] ℂ) : (tvMeasure Λ).Regular :=
  RealRMK.regular_rieszMeasure _

instance tvMeasure_isFinite (Λ : C(X, ℂ) →L[ℂ] ℂ) : IsFiniteMeasure (tvMeasure Λ) :=
  inferInstanceAs (IsFiniteMeasure (RealRMK.rieszMeasure (tvFunctional Λ)))

lemma integral_tvMeasure (Λ : C(X, ℂ) →L[ℂ] ℂ) (f : C(X, ℝ)) :
    ∫ x, f x ∂(tvMeasure Λ) = tvLin Λ f :=
  RealRMK.integral_rieszMeasure (tvFunctional Λ) ⟨f, HasCompactSupport.of_compactSpace _⟩

lemma integral_tvMeasure_of_nonneg (Λ : C(X, ℂ) →L[ℂ] ℂ) {f : C(X, ℝ)} (hf : ∀ x, 0 ≤ f x) :
    ∫ x, f x ∂(tvMeasure Λ) = tvVal Λ f := by
  rw [integral_tvMeasure, tvLin_of_nonneg Λ hf]

lemma tvMeasure_univ_toReal (Λ : C(X, ℂ) →L[ℂ] ℂ) :
    (tvMeasure Λ Set.univ).toReal = ‖Λ‖ := by
  have h := integral_tvMeasure_of_nonneg Λ (f := 1) (fun _ => zero_le_one)
  rw [tvVal_one] at h
  simpa [measureReal_def] using h

lemma norm_apply_le_integral_tvMeasure (Λ : C(X, ℂ) →L[ℂ] ℂ) (g : C(X, ℂ)) :
    ‖Λ g‖ ≤ ∫ x, ‖g x‖ ∂(tvMeasure Λ) := by
  let f : C(X, ℝ) := ⟨fun x => ‖g x‖, g.continuous.norm⟩
  calc ‖Λ g‖ ≤ tvVal Λ f := norm_apply_le_tvVal Λ (fun _ => le_rfl)
    _ = ∫ x, f x ∂(tvMeasure Λ) := (integral_tvMeasure_of_nonneg Λ (fun x => norm_nonneg (g x))).symm

lemma tvMeasure_add_le (Λ₁ Λ₂ : C(X, ℂ) →L[ℂ] ℂ) :
    tvMeasure (Λ₁ + Λ₂) ≤ tvMeasure Λ₁ + tvMeasure Λ₂ := by
  have : (tvMeasure Λ₁ + tvMeasure Λ₂).Regular := regular_add
  refine measure_le_of_nonneg_integral_le fun f hf => ?_
  have hf₁ : Integrable f (tvMeasure Λ₁) :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hf₂ : Integrable f (tvMeasure Λ₂) :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_add_measure hf₁ hf₂, integral_tvMeasure_of_nonneg _ hf,
    integral_tvMeasure_of_nonneg _ hf, integral_tvMeasure_of_nonneg _ hf]
  refine csSup_le (tvSet_nonempty (Λ₁ + Λ₂) hf) ?_
  rintro r ⟨g, hg, rfl⟩
  calc ‖(Λ₁ + Λ₂) g‖ = ‖Λ₁ g + Λ₂ g‖ := rfl
    _ ≤ ‖Λ₁ g‖ + ‖Λ₂ g‖ := norm_add_le _ _
    _ ≤ tvVal Λ₁ f + tvVal Λ₂ f := add_le_add (norm_apply_le_tvVal Λ₁ hg) (norm_apply_le_tvVal Λ₂ hg)

lemma tvMeasure_neg (Λ : C(X, ℂ) →L[ℂ] ℂ) : tvMeasure (-Λ) = tvMeasure Λ := by
  refine Measure.ext_of_integral_eq_on_compactlySupported fun f => ?_
  have hval : ∀ h : C(X, ℝ), tvVal (-Λ) h = tvVal Λ h := fun h => by
    dsimp only [tvVal, tvSet]
    congr 1; ext r; simp
  have hlin : tvLin (-Λ) f.toContinuousMap = tvLin Λ f.toContinuousMap := by
    dsimp only [tvLin]; rw [hval, hval]
  exact (RealRMK.integral_rieszMeasure (tvFunctional (-Λ)) f).trans
    (hlin.trans (RealRMK.integral_rieszMeasure (tvFunctional Λ) f).symm)

lemma tvMeasure_sub_le (Λ₁ Λ₂ : C(X, ℂ) →L[ℂ] ℂ) :
    tvMeasure (Λ₁ - Λ₂) ≤ tvMeasure Λ₁ + tvMeasure Λ₂ := by
  rw [sub_eq_add_neg]
  exact (tvMeasure_add_le Λ₁ (-Λ₂)).trans (by rw [tvMeasure_neg])

lemma tvMeasure_smul_le (c : ℂ) (Λ : C(X, ℂ) →L[ℂ] ℂ) :
    tvMeasure (c • Λ) ≤ ENNReal.ofReal ‖c‖ • tvMeasure Λ := by
  have : (ENNReal.ofReal ‖c‖ • tvMeasure Λ).Regular :=
    Measure.Regular.smul ENNReal.ofReal_ne_top
  have : IsFiniteMeasure (ENNReal.ofReal ‖c‖ • tvMeasure Λ) := by
    constructor
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  refine measure_le_of_nonneg_integral_le fun f hf => ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal (norm_nonneg c), smul_eq_mul,
    integral_tvMeasure_of_nonneg _ hf, integral_tvMeasure_of_nonneg _ hf]
  refine csSup_le (tvSet_nonempty (c • Λ) hf) ?_
  rintro r ⟨g, hg, rfl⟩
  change ‖c * Λ g‖ ≤ ‖c‖ * tvVal Λ f
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_apply_le_tvVal Λ hg) (norm_nonneg c)

lemma tvMeasure_zero : tvMeasure (0 : C(X, ℂ) →L[ℂ] ℂ) = 0 := by
  rw [← Measure.measure_univ_eq_zero]
  have h := tvMeasure_univ_toReal (0 : C(X, ℂ) →L[ℂ] ℂ)
  rw [norm_zero] at h
  exact (ENNReal.toReal_eq_zero_iff _).mp h |>.resolve_right (measure_ne_top _ _)

noncomputable def ofRealC (f : C(X, ℝ)) : C(X, ℂ) :=
  ⟨fun x => (f x : ℂ), Complex.continuous_ofReal.comp f.continuous⟩

omit [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] in
lemma ofRealC_add (f g : C(X, ℝ)) : ofRealC (f + g) = ofRealC f + ofRealC g := by
  ext x; simp [ofRealC]

omit [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] in
lemma ofRealC_smul (c : ℝ) (f : C(X, ℝ)) : ofRealC (c • f) = (c : ℂ) • ofRealC f := by
  ext x; simp [ofRealC]

omit [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] in
lemma norm_ofRealC_apply (f : C(X, ℝ)) (x : X) : ‖ofRealC f x‖ = |f x| := by
  simp [ofRealC]

noncomputable def partFunctional (Λ : C(X, ℂ) →L[ℂ] ℂ) (sign : ℝ) (hsign : |sign| ≤ 1)
    (proj : ℂ →ₗ[ℝ] ℝ) (hproj : ∀ z, |proj z| ≤ ‖z‖) : C_c(X, ℝ) →ₚ[ℝ] ℝ where
  toFun f := (tvLin Λ f.toContinuousMap + sign * proj (Λ (ofRealC f.toContinuousMap))) / 2
  map_add' f g := by
    rw [show (f + g).toContinuousMap = f.toContinuousMap + g.toContinuousMap from rfl,
      tvLin_add, ofRealC_add, map_add, map_add]
    ring
  map_smul' c f := by
    rw [show (c • f).toContinuousMap = c • f.toContinuousMap from rfl,
      tvLin_smul, ofRealC_smul, map_smul, show (c : ℂ) • Λ (ofRealC f.toContinuousMap) =
        c • Λ (ofRealC f.toContinuousMap) from rfl, proj.map_smul]
    simp only [RingHom.id_apply, smul_eq_mul]
    ring
  monotone' f g hfg := by
    have hd_nn : ∀ x, 0 ≤ (g.toContinuousMap - f.toContinuousMap) x := fun x => sub_nonneg.mpr (hfg x)
    have htv : tvLin Λ (g.toContinuousMap - f.toContinuousMap) =
        tvLin Λ g.toContinuousMap - tvLin Λ f.toContinuousMap := by
      rw [sub_eq_add_neg, tvLin_add, ← neg_one_smul ℝ f.toContinuousMap, tvLin_smul]; ring
    have hbd : |sign * proj (Λ (ofRealC (g.toContinuousMap - f.toContinuousMap)))| ≤
        tvLin Λ (g.toContinuousMap - f.toContinuousMap) := by
      rw [tvLin_of_nonneg Λ hd_nn, abs_mul]
      calc |sign| * |proj (Λ (ofRealC (g.toContinuousMap - f.toContinuousMap)))|
          ≤ 1 * ‖Λ (ofRealC (g.toContinuousMap - f.toContinuousMap))‖ :=
            mul_le_mul hsign (hproj _) (abs_nonneg _) zero_le_one
        _ = ‖Λ (ofRealC (g.toContinuousMap - f.toContinuousMap))‖ := one_mul _
        _ ≤ tvVal Λ (g.toContinuousMap - f.toContinuousMap) :=
            norm_apply_le_tvVal Λ fun x => by
              rw [norm_ofRealC_apply, abs_of_nonneg (hd_nn x)]
    have hofsub : ofRealC (g.toContinuousMap - f.toContinuousMap) =
        ofRealC g.toContinuousMap - ofRealC f.toContinuousMap := by
      ext x; simp [ofRealC]
    rw [hofsub, map_sub, map_sub] at hbd
    have hge := (abs_le.mp hbd).1
    linarith

lemma rieszMeasure_partFunctional_le (Λ : C(X, ℂ) →L[ℂ] ℂ) (sign : ℝ) (hsign : |sign| ≤ 1)
    (proj : ℂ →ₗ[ℝ] ℝ) (hproj : ∀ z, |proj z| ≤ ‖z‖) :
    RealRMK.rieszMeasure (partFunctional Λ sign hsign proj hproj) ≤ tvMeasure Λ := by
  refine measure_le_of_nonneg_integral_le fun f hf => ?_
  rw [integral_tvMeasure_of_nonneg Λ hf]
  have h1 := RealRMK.integral_rieszMeasure (partFunctional Λ sign hsign proj hproj)
    ⟨f, HasCompactSupport.of_compactSpace _⟩
  change ∫ x, f x ∂(RealRMK.rieszMeasure (partFunctional Λ sign hsign proj hproj)) =
    (tvLin Λ f + sign * proj (Λ (ofRealC f))) / 2 at h1
  rw [h1, tvLin_of_nonneg Λ hf]
  have hbd : sign * proj (Λ (ofRealC f)) ≤ tvVal Λ f := by
    calc sign * proj (Λ (ofRealC f))
        ≤ |sign * proj (Λ (ofRealC f))| := le_abs_self _
      _ = |sign| * |proj (Λ (ofRealC f))| := abs_mul _ _
      _ ≤ 1 * ‖Λ (ofRealC f)‖ := mul_le_mul hsign (hproj _) (abs_nonneg _) zero_le_one
      _ = ‖Λ (ofRealC f)‖ := one_mul _
      _ ≤ tvVal Λ f := norm_apply_le_tvVal Λ fun x => by
          rw [norm_ofRealC_apply, abs_of_nonneg (hf x)]
  linarith

noncomputable def rePosMeasure (Λ : C(X, ℂ) →L[ℂ] ℂ) : Measure X :=
  RealRMK.rieszMeasure (partFunctional Λ 1 (by norm_num) Complex.reLm fun z => Complex.abs_re_le_norm z)

noncomputable def reNegMeasure (Λ : C(X, ℂ) →L[ℂ] ℂ) : Measure X :=
  RealRMK.rieszMeasure (partFunctional Λ (-1) (by norm_num) Complex.reLm fun z => Complex.abs_re_le_norm z)

noncomputable def imPosMeasure (Λ : C(X, ℂ) →L[ℂ] ℂ) : Measure X :=
  RealRMK.rieszMeasure (partFunctional Λ 1 (by norm_num) Complex.imLm fun z => Complex.abs_im_le_norm z)

noncomputable def imNegMeasure (Λ : C(X, ℂ) →L[ℂ] ℂ) : Measure X :=
  RealRMK.rieszMeasure (partFunctional Λ (-1) (by norm_num) Complex.imLm fun z => Complex.abs_im_le_norm z)

noncomputable def densityRe (Λ : C(X, ℂ) →L[ℂ] ℂ) (x : X) : ℝ :=
  ((rePosMeasure Λ).rnDeriv (tvMeasure Λ) x).toReal -
    ((reNegMeasure Λ).rnDeriv (tvMeasure Λ) x).toReal

noncomputable def densityIm (Λ : C(X, ℂ) →L[ℂ] ℂ) (x : X) : ℝ :=
  ((imPosMeasure Λ).rnDeriv (tvMeasure Λ) x).toReal -
    ((imNegMeasure Λ).rnDeriv (tvMeasure Λ) x).toReal

noncomputable def density (Λ : C(X, ℂ) →L[ℂ] ℂ) (x : X) : ℂ :=
  (densityRe Λ x : ℂ) + (densityIm Λ x : ℂ) * Complex.I

lemma measurable_density (Λ : C(X, ℂ) →L[ℂ] ℂ) : Measurable (density Λ) := by
  have hm1 : Measurable (densityRe Λ) :=
    ((Measure.measurable_rnDeriv _ _).ennreal_toReal).sub
      ((Measure.measurable_rnDeriv _ _).ennreal_toReal)
  have hm2 : Measurable (densityIm Λ) :=
    ((Measure.measurable_rnDeriv _ _).ennreal_toReal).sub
      ((Measure.measurable_rnDeriv _ _).ennreal_toReal)
  exact (Complex.continuous_ofReal.measurable.comp hm1).add
    ((Complex.continuous_ofReal.measurable.comp hm2).mul measurable_const)

lemma ae_norm_density_le_two (Λ : C(X, ℂ) →L[ℂ] ℂ) :
    ∀ᵐ x ∂(tvMeasure Λ), ‖density Λ x‖ ≤ 2 := by
  have h1 := Measure.rnDeriv_le_one_of_le (rieszMeasure_partFunctional_le Λ 1 (by norm_num) Complex.reLm fun z => Complex.abs_re_le_norm z)
  have h2 := Measure.rnDeriv_le_one_of_le (rieszMeasure_partFunctional_le Λ (-1) (by norm_num) Complex.reLm fun z => Complex.abs_re_le_norm z)
  have h3 := Measure.rnDeriv_le_one_of_le (rieszMeasure_partFunctional_le Λ 1 (by norm_num) Complex.imLm fun z => Complex.abs_im_le_norm z)
  have h4 := Measure.rnDeriv_le_one_of_le (rieszMeasure_partFunctional_le Λ (-1) (by norm_num) Complex.imLm fun z => Complex.abs_im_le_norm z)
  filter_upwards [h1, h2, h3, h4] with x hx1 hx2 hx3 hx4
  have htr : ∀ a : ℝ≥0∞, a ≤ 1 → 0 ≤ a.toReal ∧ a.toReal ≤ 1 := fun a ha =>
    ⟨ENNReal.toReal_nonneg, (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top ha) ENNReal.one_ne_top).mpr ha⟩
  have hre : |densityRe Λ x| ≤ 1 := by
    rcases htr _ hx1 with ⟨h1l, h1u⟩
    rcases htr _ hx2 with ⟨h2l, h2u⟩
    dsimp only [densityRe, rePosMeasure, reNegMeasure]; rw [abs_le]; constructor <;> linarith
  have him : |densityIm Λ x| ≤ 1 := by
    rcases htr _ hx3 with ⟨h3l, h3u⟩
    rcases htr _ hx4 with ⟨h4l, h4u⟩
    dsimp only [densityIm, imPosMeasure, imNegMeasure]; rw [abs_le]; constructor <;> linarith
  calc ‖density Λ x‖ = ‖(densityRe Λ x : ℂ) + (densityIm Λ x : ℂ) * Complex.I‖ := rfl
    _ ≤ ‖(densityRe Λ x : ℂ)‖ + ‖(densityIm Λ x : ℂ) * Complex.I‖ := norm_add_le _ _
    _ = |densityRe Λ x| + |densityIm Λ x| := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ 1 + 1 := add_le_add hre him
    _ = 2 := by norm_num

lemma apply_eq_integral_density (Λ : C(X, ℂ) →L[ℂ] ℂ) (g : C(X, ℂ)) :
    Λ g = ∫ x, g x * density Λ x ∂(tvMeasure Λ) := by
  have hpart : ∀ (sign : ℝ) (hsign : |sign| ≤ 1) (proj : ℂ →ₗ[ℝ] ℝ)
      (hproj : ∀ z, |proj z| ≤ ‖z‖) (f : C(X, ℝ)),
      ∫ x, f x * ((RealRMK.rieszMeasure (partFunctional Λ sign hsign proj hproj)).rnDeriv
        (tvMeasure Λ) x).toReal ∂(tvMeasure Λ) =
      (tvLin Λ f + sign * proj (Λ (ofRealC f))) / 2 := by
    intro sign hsign proj hproj f
    let ν := RealRMK.rieszMeasure (partFunctional Λ sign hsign proj hproj)
    have hle : ν ≤ tvMeasure Λ := rieszMeasure_partFunctional_le Λ sign hsign proj hproj
    have hac : ν ≪ tvMeasure Λ := hle.absolutelyContinuous
    have hmul : (fun x => f x * (ν.rnDeriv (tvMeasure Λ) x).toReal) =
        fun x => (ν.rnDeriv (tvMeasure Λ) x).toReal • f x := by
      ext x; simp [mul_comm]
    rw [hmul, ← integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv _ _)
      (Measure.rnDeriv_lt_top _ _), Measure.withDensity_rnDeriv_eq _ _ hac]
    exact RealRMK.integral_rieszMeasure (partFunctional Λ sign hsign proj hproj)
      ⟨f, HasCompactSupport.of_compactSpace _⟩
  have hreal : ∀ f : C(X, ℝ), Λ (ofRealC f) = ∫ x, (f x : ℂ) * density Λ x ∂(tvMeasure Λ) := by
    intro f
    have hre_int1 : Integrable (fun x => f x * ((rePosMeasure Λ).rnDeriv (tvMeasure Λ) x).toReal) (tvMeasure Λ) := by
      have hbd : ∀ᵐ x ∂(tvMeasure Λ),
          ‖f x * ((rePosMeasure Λ).rnDeriv (tvMeasure Λ) x).toReal‖ ≤ ‖f‖ := by
        filter_upwards [Measure.rnDeriv_le_one_of_le (rieszMeasure_partFunctional_le Λ 1 (by norm_num) Complex.reLm fun z => Complex.abs_re_le_norm z)] with x hx
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
        have h1 : ((rePosMeasure Λ).rnDeriv (tvMeasure Λ) x).toReal ≤ 1 :=
          (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hx) ENNReal.one_ne_top).mpr hx
        calc |f x| * ((rePosMeasure Λ).rnDeriv (tvMeasure Λ) x).toReal
            ≤ ‖f‖ * 1 := mul_le_mul (ContinuousMap.norm_coe_le_norm f x) h1 ENNReal.toReal_nonneg (norm_nonneg f)
          _ = ‖f‖ := mul_one _
      exact Integrable.mono' (integrable_const ‖f‖)
        (f.continuous.aestronglyMeasurable.mul (Measure.measurable_rnDeriv _ _).ennreal_toReal.aestronglyMeasurable) hbd
    have hre_int2 : Integrable (fun x => f x * ((reNegMeasure Λ).rnDeriv (tvMeasure Λ) x).toReal) (tvMeasure Λ) := by
      have hbd : ∀ᵐ x ∂(tvMeasure Λ),
          ‖f x * ((reNegMeasure Λ).rnDeriv (tvMeasure Λ) x).toReal‖ ≤ ‖f‖ := by
        filter_upwards [Measure.rnDeriv_le_one_of_le (rieszMeasure_partFunctional_le Λ (-1) (by norm_num) Complex.reLm fun z => Complex.abs_re_le_norm z)] with x hx
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
        have h1 : ((reNegMeasure Λ).rnDeriv (tvMeasure Λ) x).toReal ≤ 1 :=
          (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hx) ENNReal.one_ne_top).mpr hx
        calc |f x| * ((reNegMeasure Λ).rnDeriv (tvMeasure Λ) x).toReal
            ≤ ‖f‖ * 1 := mul_le_mul (ContinuousMap.norm_coe_le_norm f x) h1 ENNReal.toReal_nonneg (norm_nonneg f)
          _ = ‖f‖ := mul_one _
      exact Integrable.mono' (integrable_const ‖f‖)
        (f.continuous.aestronglyMeasurable.mul (Measure.measurable_rnDeriv _ _).ennreal_toReal.aestronglyMeasurable) hbd
    have him_int1 : Integrable (fun x => f x * ((imPosMeasure Λ).rnDeriv (tvMeasure Λ) x).toReal) (tvMeasure Λ) := by
      have hbd : ∀ᵐ x ∂(tvMeasure Λ),
          ‖f x * ((imPosMeasure Λ).rnDeriv (tvMeasure Λ) x).toReal‖ ≤ ‖f‖ := by
        filter_upwards [Measure.rnDeriv_le_one_of_le (rieszMeasure_partFunctional_le Λ 1 (by norm_num) Complex.imLm fun z => Complex.abs_im_le_norm z)] with x hx
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
        have h1 : ((imPosMeasure Λ).rnDeriv (tvMeasure Λ) x).toReal ≤ 1 :=
          (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hx) ENNReal.one_ne_top).mpr hx
        calc |f x| * ((imPosMeasure Λ).rnDeriv (tvMeasure Λ) x).toReal
            ≤ ‖f‖ * 1 := mul_le_mul (ContinuousMap.norm_coe_le_norm f x) h1 ENNReal.toReal_nonneg (norm_nonneg f)
          _ = ‖f‖ := mul_one _
      exact Integrable.mono' (integrable_const ‖f‖)
        (f.continuous.aestronglyMeasurable.mul (Measure.measurable_rnDeriv _ _).ennreal_toReal.aestronglyMeasurable) hbd
    have him_int2 : Integrable (fun x => f x * ((imNegMeasure Λ).rnDeriv (tvMeasure Λ) x).toReal) (tvMeasure Λ) := by
      have hbd : ∀ᵐ x ∂(tvMeasure Λ),
          ‖f x * ((imNegMeasure Λ).rnDeriv (tvMeasure Λ) x).toReal‖ ≤ ‖f‖ := by
        filter_upwards [Measure.rnDeriv_le_one_of_le (rieszMeasure_partFunctional_le Λ (-1) (by norm_num) Complex.imLm fun z => Complex.abs_im_le_norm z)] with x hx
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
        have h1 : ((imNegMeasure Λ).rnDeriv (tvMeasure Λ) x).toReal ≤ 1 :=
          (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hx) ENNReal.one_ne_top).mpr hx
        calc |f x| * ((imNegMeasure Λ).rnDeriv (tvMeasure Λ) x).toReal
            ≤ ‖f‖ * 1 := mul_le_mul (ContinuousMap.norm_coe_le_norm f x) h1 ENNReal.toReal_nonneg (norm_nonneg f)
          _ = ‖f‖ := mul_one _
      exact Integrable.mono' (integrable_const ‖f‖)
        (f.continuous.aestronglyMeasurable.mul (Measure.measurable_rnDeriv _ _).ennreal_toReal.aestronglyMeasurable) hbd
    have hre_eq : (Λ (ofRealC f)).re = ∫ x, f x * densityRe Λ x ∂(tvMeasure Λ) := by
      have hsub : (fun x => f x * densityRe Λ x) =
          fun x => f x * ((rePosMeasure Λ).rnDeriv (tvMeasure Λ) x).toReal -
            f x * ((reNegMeasure Λ).rnDeriv (tvMeasure Λ) x).toReal := by
        ext x; dsimp only [densityRe]; ring
      rw [hsub, integral_sub hre_int1 hre_int2]
      dsimp only [rePosMeasure, reNegMeasure]
      rw [hpart 1 (by norm_num) Complex.reLm (fun z => Complex.abs_re_le_norm z) f,
        hpart (-1) (by norm_num) Complex.reLm (fun z => Complex.abs_re_le_norm z) f]
      simp only [Complex.reLm_coe]; ring
    have him_eq : (Λ (ofRealC f)).im = ∫ x, f x * densityIm Λ x ∂(tvMeasure Λ) := by
      have hsub : (fun x => f x * densityIm Λ x) =
          fun x => f x * ((imPosMeasure Λ).rnDeriv (tvMeasure Λ) x).toReal -
            f x * ((imNegMeasure Λ).rnDeriv (tvMeasure Λ) x).toReal := by
        ext x; dsimp only [densityIm]; ring
      rw [hsub, integral_sub him_int1 him_int2]
      dsimp only [imPosMeasure, imNegMeasure]
      rw [hpart 1 (by norm_num) Complex.imLm (fun z => Complex.abs_im_le_norm z) f,
        hpart (-1) (by norm_num) Complex.imLm (fun z => Complex.abs_im_le_norm z) f]
      simp only [Complex.imLm_coe]; ring
    have hre_sub_int : Integrable (fun x => f x * densityRe Λ x) (tvMeasure Λ) := by
      have hsub : (fun x => f x * densityRe Λ x) =
          fun x => f x * ((rePosMeasure Λ).rnDeriv (tvMeasure Λ) x).toReal -
            f x * ((reNegMeasure Λ).rnDeriv (tvMeasure Λ) x).toReal := by
        ext x; dsimp only [densityRe]; ring
      rw [hsub]; exact hre_int1.sub hre_int2
    have him_sub_int : Integrable (fun x => f x * densityIm Λ x) (tvMeasure Λ) := by
      have hsub : (fun x => f x * densityIm Λ x) =
          fun x => f x * ((imPosMeasure Λ).rnDeriv (tvMeasure Λ) x).toReal -
            f x * ((imNegMeasure Λ).rnDeriv (tvMeasure Λ) x).toReal := by
        ext x; dsimp only [densityIm]; ring
      rw [hsub]; exact him_int1.sub him_int2
    have hsplit : (fun x => (f x : ℂ) * density Λ x) =
        fun x => Complex.ofRealCLM (f x * densityRe Λ x) +
          Complex.ofRealCLM (f x * densityIm Λ x) * Complex.I := by
      ext x; dsimp only [density, Complex.ofRealCLM_apply]; push_cast; ring
    rw [hsplit, integral_add (Complex.ofRealCLM.integrable_comp hre_sub_int)
      ((Complex.ofRealCLM.integrable_comp him_sub_int).mul_const Complex.I),
      integral_mul_const, Complex.ofRealCLM.integral_comp_comm hre_sub_int,
      Complex.ofRealCLM.integral_comp_comm him_sub_int]
    simp only [Complex.ofRealCLM_apply]
    rw [← hre_eq, ← him_eq, Complex.re_add_im]
  let gRe : C(X, ℝ) := ⟨fun x => (g x).re, Complex.continuous_re.comp g.continuous⟩
  let gIm : C(X, ℝ) := ⟨fun x => (g x).im, Complex.continuous_im.comp g.continuous⟩
  have hg_decomp : g = ofRealC gRe + Complex.I • ofRealC gIm := by
    ext x
    change g x = ((g x).re : ℂ) + Complex.I * ((g x).im : ℂ)
    rw [mul_comm]; exact (Complex.re_add_im (g x)).symm
  have hint : ∀ f : C(X, ℝ), Integrable (fun x => (f x : ℂ) * density Λ x) (tvMeasure Λ) := fun f => by
    refine Integrable.mono' (integrable_const (‖f‖ * 2))
      ((Complex.continuous_ofReal.comp f.continuous).aestronglyMeasurable.mul
        (measurable_density Λ).aestronglyMeasurable) ?_
    filter_upwards [ae_norm_density_le_two Λ] with x hx
    rw [norm_mul, Complex.norm_real]
    exact mul_le_mul (ContinuousMap.norm_coe_le_norm f x) hx (norm_nonneg _) (norm_nonneg f)
  conv_lhs => rw [hg_decomp]
  have hI : Integrable (fun x => Complex.I • ((gIm x : ℂ) * density Λ x)) (tvMeasure Λ) :=
    (hint gIm).smul Complex.I
  rw [map_add, map_smul, hreal gRe, hreal gIm, ← integral_smul, ← integral_add (hint gRe) hI]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have hx : g x = ((gRe x : ℂ) + Complex.I * (gIm x : ℂ)) := by
    change g x = ((g x).re : ℂ) + Complex.I * ((g x).im : ℂ)
    rw [mul_comm]; exact (Complex.re_add_im (g x)).symm
  dsimp only
  rw [hx, smul_eq_mul]; ring

lemma norm_integral_density_le (Λ : C(X, ℂ) →L[ℂ] ℂ) {h : X → ℂ} (hh : Integrable h (tvMeasure Λ)) :
    ‖∫ x, h x * density Λ x ∂(tvMeasure Λ)‖ ≤ ∫ x, ‖h x‖ ∂(tvMeasure Λ) := by
  let ρ := tvMeasure Λ
  have : ρ.WeaklyRegular := inferInstance
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨gB, hg_int, _⟩ := hh.exists_boundedContinuous_integral_sub_le (ε := ε / 3) (by linarith)
  let g : C(X, ℂ) := gB.toContinuousMap
  have hprod_int : ∀ u : X → ℂ, Integrable u ρ → Integrable (fun x => u x * density Λ x) ρ := fun u hu => by
    refine Integrable.mono' (hu.norm.const_mul 2)
      (hu.aestronglyMeasurable.mul (measurable_density Λ).aestronglyMeasurable) ?_
    filter_upwards [ae_norm_density_le_two Λ] with x hx
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  have hg_int_fun : Integrable g ρ :=
    g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hdiff_int : ‖∫ x, h x * density Λ x ∂ρ - ∫ x, g x * density Λ x ∂ρ‖ ≤ 2 * (ε / 3) := by
    rw [← integral_sub (hprod_int h hh) (hprod_int g hg_int_fun)]
    calc ‖∫ x, (h x * density Λ x - g x * density Λ x) ∂ρ‖
        ≤ ∫ x, ‖h x * density Λ x - g x * density Λ x‖ ∂ρ := norm_integral_le_integral_norm _
      _ ≤ ∫ x, 2 * ‖h x - g x‖ ∂ρ := by
          refine integral_mono_ae ((hprod_int h hh).sub (hprod_int g hg_int_fun)).norm
            ((hh.sub hg_int_fun).norm.const_mul 2) ?_
          filter_upwards [ae_norm_density_le_two Λ] with x hx
          rw [← sub_mul, norm_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
      _ = 2 * ∫ x, ‖h x - g x‖ ∂ρ := integral_const_mul _ _
      _ ≤ 2 * (ε / 3) := mul_le_mul_of_nonneg_left hg_int (by norm_num)
  have hnorm_diff : ∫ x, ‖g x‖ ∂ρ ≤ ∫ x, ‖h x‖ ∂ρ + ε / 3 := by
    have hsub_n : Integrable (fun x => ‖h x - g x‖) ρ := (hh.sub hg_int_fun).norm
    have hle : ∫ x, ‖g x‖ ∂ρ ≤ ∫ x, (‖h x‖ + ‖h x - g x‖) ∂ρ := by
      refine integral_mono hg_int_fun.norm (hh.norm.add hsub_n) fun x => ?_
      have htr := norm_sub_le (h x) (h x - g x)
      simpa using htr
    rw [integral_add hh.norm hsub_n] at hle
    change ∫ x, ‖h x - g x‖ ∂tvMeasure Λ ≤ ε / 3 at hg_int
    dsimp only [ρ] at hle ⊢
    linarith
  have hΛg : ‖∫ x, g x * density Λ x ∂ρ‖ ≤ ∫ x, ‖g x‖ ∂ρ := by
    rw [← apply_eq_integral_density Λ g]
    exact norm_apply_le_integral_tvMeasure Λ g
  calc ‖∫ x, h x * density Λ x ∂ρ‖
      ≤ ‖∫ x, g x * density Λ x ∂ρ‖ + ‖∫ x, h x * density Λ x ∂ρ - ∫ x, g x * density Λ x ∂ρ‖ := by
        simpa using norm_le_norm_add_norm_sub' (∫ x, h x * density Λ x ∂ρ) (∫ x, g x * density Λ x ∂ρ)
    _ ≤ ∫ x, ‖g x‖ ∂ρ + 2 * (ε / 3) := add_le_add hΛg hdiff_int
    _ ≤ (∫ x, ‖h x‖ ∂ρ + ε / 3) + 2 * (ε / 3) := by linarith
    _ = ∫ x, ‖h x‖ ∂ρ + ε := by ring

lemma ae_norm_density_le_one (Λ : C(X, ℂ) →L[ℂ] ℂ) :
    ∀ᵐ x ∂(tvMeasure Λ), ‖density Λ x‖ ≤ 1 := by
  let ρ := tvMeasure Λ
  let E : Set X := {x | 1 < ‖density Λ x‖}
  have hEm : MeasurableSet E := measurableSet_lt measurable_const (measurable_density Λ).norm
  let h : X → ℂ := E.indicator fun x => star (density Λ x) / (‖density Λ x‖ : ℂ)
  have hh_meas : Measurable h :=
    (((continuous_star.measurable.comp (measurable_density Λ)).div
      (Complex.continuous_ofReal.measurable.comp (measurable_density Λ).norm)).indicator hEm)
  have hh_norm : ∀ x, ‖h x‖ = E.indicator (fun _ => (1 : ℝ)) x := fun x => by
    dsimp only [h]
    by_cases hx : x ∈ E
    · have hpos : 0 < ‖density Λ x‖ := lt_trans zero_lt_one hx
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, norm_div, norm_star,
        Complex.norm_real, Real.norm_of_nonneg hpos.le, div_self hpos.ne']
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, norm_zero]
  have hh_int : Integrable h ρ := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) hh_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [hh_norm x]
    by_cases hx : x ∈ E <;> simp [hx]
  have hprod : ∀ x, h x * density Λ x = ((E.indicator (fun y => ‖density Λ y‖) x : ℝ) : ℂ) := fun x => by
    dsimp only [h]
    by_cases hx : x ∈ E
    · have hpos : 0 < ‖density Λ x‖ := lt_trans zero_lt_one hx
      have hnz : (‖density Λ x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, div_mul_eq_mul_div,
        Complex.star_def, Complex.conj_mul', div_eq_iff hnz]
      ring
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, zero_mul, Complex.ofReal_zero]
  have hE_int_norm : Integrable (E.indicator fun y => ‖density Λ y‖) ρ := by
    refine Integrable.mono' (integrable_const (2 : ℝ))
      ((measurable_density Λ).norm.indicator hEm).aestronglyMeasurable ?_
    filter_upwards [ae_norm_density_le_two Λ] with x hx
    by_cases hxE : x ∈ E
    · simpa [hxE] using hx
    · simp [hxE]
  have hle : ∫ x, E.indicator (fun y => ‖density Λ y‖) x ∂ρ ≤ ∫ x, E.indicator (fun _ => (1 : ℝ)) x ∂ρ := by
    have h1 := norm_integral_density_le Λ hh_int
    have h2 : ∫ x, h x * density Λ x ∂ρ = ((∫ x, E.indicator (fun y => ‖density Λ y‖) x ∂ρ : ℝ) : ℂ) := by
      simp_rw [hprod]
      exact Complex.ofRealCLM.integral_comp_comm hE_int_norm
    rw [h2, Complex.norm_real, Real.norm_of_nonneg (integral_nonneg fun x => by
      by_cases hx : x ∈ E <;> simp [hx, norm_nonneg])] at h1
    simpa [hh_norm] using h1
  have hdiff_le : ∫ x, E.indicator (fun y => ‖density Λ y‖ - 1) x ∂ρ ≤ 0 := by
    have hsub : (fun x => E.indicator (fun y => ‖density Λ y‖ - 1) x) =
        fun x => E.indicator (fun y => ‖density Λ y‖) x - E.indicator (fun _ => (1 : ℝ)) x := by
      ext x; by_cases hx : x ∈ E <;> simp [hx]
    have h1_int : Integrable (E.indicator fun _ => (1 : ℝ)) ρ :=
      (integrableOn_const (hs := measure_ne_top ρ E)).integrable_indicator hEm
    rw [hsub, integral_sub hE_int_norm h1_int]
    linarith
  have hdiff_nn : ∀ x, 0 ≤ E.indicator (fun y => ‖density Λ y‖ - 1) x := fun x => by
    by_cases hx : x ∈ E
    · rw [Set.indicator_of_mem hx]; exact sub_nonneg.mpr (le_of_lt hx)
    · rw [Set.indicator_of_notMem hx]
  have hdiff_eq0 : ∫ x, E.indicator (fun y => ‖density Λ y‖ - 1) x ∂ρ = 0 :=
    le_antisymm hdiff_le (integral_nonneg hdiff_nn)
  have hdiff_int : Integrable (E.indicator fun y => ‖density Λ y‖ - 1) ρ := by
    have hsub : (E.indicator fun y => ‖density Λ y‖ - 1) =
        (E.indicator fun y => ‖density Λ y‖) - (E.indicator fun _ => (1 : ℝ)) := by
      ext x; by_cases hx : x ∈ E <;> simp [hx]
    rw [hsub]
    exact hE_int_norm.sub ((integrableOn_const (hs := measure_ne_top ρ E)).integrable_indicator hEm)
  have hae0 := (integral_eq_zero_iff_of_nonneg hdiff_nn hdiff_int).mp hdiff_eq0
  filter_upwards [hae0] with x hx
  by_contra hgt
  push Not at hgt
  have hxE : x ∈ E := hgt
  rw [Pi.zero_apply, Set.indicator_of_mem hxE] at hx
  linarith

lemma ae_norm_density_eq_one (Λ : C(X, ℂ) →L[ℂ] ℂ) :
    ∀ᵐ x ∂(tvMeasure Λ), ‖density Λ x‖ = 1 := by
  let ρ := tvMeasure Λ
  have hnorm_le : ‖Λ‖ ≤ ∫ x, ‖density Λ x‖ ∂ρ := by
    refine ContinuousLinearMap.opNorm_le_bound Λ (integral_nonneg fun _ => norm_nonneg _) fun g => ?_
    rw [apply_eq_integral_density Λ g]
    have hint_gd : Integrable (fun x => g x * density Λ x) ρ := by
      refine Integrable.mono' (integrable_const (‖g‖ * 2))
        (g.continuous.aestronglyMeasurable.mul (measurable_density Λ).aestronglyMeasurable) ?_
      filter_upwards [ae_norm_density_le_two Λ] with x hx
      rw [norm_mul]
      exact mul_le_mul (ContinuousMap.norm_coe_le_norm g x) hx (norm_nonneg _) (norm_nonneg g)
    have hint_d : Integrable (fun x => ‖density Λ x‖) ρ := by
      refine Integrable.mono' (integrable_const (2 : ℝ))
        (measurable_density Λ).norm.aestronglyMeasurable ?_
      filter_upwards [ae_norm_density_le_two Λ] with x hx
      simpa using hx
    calc ‖∫ x, g x * density Λ x ∂ρ‖ ≤ ∫ x, ‖g x * density Λ x‖ ∂ρ := norm_integral_le_integral_norm _
      _ ≤ ∫ x, ‖g‖ * ‖density Λ x‖ ∂ρ := by
          refine integral_mono hint_gd.norm (hint_d.const_mul ‖g‖) fun x => ?_
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm g x) (norm_nonneg _)
      _ = ‖g‖ * ∫ x, ‖density Λ x‖ ∂ρ := integral_const_mul _ _
      _ = (∫ x, ‖density Λ x‖ ∂ρ) * ‖g‖ := mul_comm _ _
  have hint_d : Integrable (fun x => ‖density Λ x‖) ρ := by
    refine Integrable.mono' (integrable_const (2 : ℝ))
      (measurable_density Λ).norm.aestronglyMeasurable ?_
    filter_upwards [ae_norm_density_le_two Λ] with x hx
    simpa using hx
  have hsub_int : Integrable (fun x => 1 - ‖density Λ x‖) ρ := (integrable_const 1).sub hint_d
  have hsub_nn : 0 ≤ᵐ[ρ] fun x => 1 - ‖density Λ x‖ := by
    filter_upwards [ae_norm_density_le_one Λ] with x hx
    exact sub_nonneg.mpr hx
  have hsub_le0 : ∫ x, (1 - ‖density Λ x‖) ∂ρ ≤ 0 := by
    rw [integral_sub (integrable_const 1) hint_d]
    have h1 : ∫ _ : X, (1 : ℝ) ∂ρ = ‖Λ‖ := by
      simpa [measureReal_def] using tvMeasure_univ_toReal Λ
    linarith
  have hsub_eq0 : ∫ x, (1 - ‖density Λ x‖) ∂ρ = 0 :=
    le_antisymm hsub_le0 (integral_nonneg_of_ae hsub_nn)
  have hae := (integral_eq_zero_iff_of_nonneg_ae hsub_nn hsub_int).mp hsub_eq0
  filter_upwards [hae] with x hx
  rw [Pi.zero_apply] at hx
  linarith

end TotalVariationAndDensity

section OfDensityAndComp

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X]

noncomputable def mulRight (Λ : C(X, ℂ) →L[ℂ] ℂ) (f : C(X, ℂ)) : C(X, ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun g => Λ (f * g)
      map_add' := fun g₁ g₂ => by rw [mul_add, map_add]
      map_smul' := fun c g => by rw [mul_smul_comm, map_smul]; rfl }
    (‖Λ‖ * ‖f‖) fun g => by
      calc ‖Λ (f * g)‖ ≤ ‖Λ‖ * ‖f * g‖ := Λ.le_opNorm _
        _ ≤ ‖Λ‖ * (‖f‖ * ‖g‖) := mul_le_mul_of_nonneg_left (norm_mul_le f g) (norm_nonneg Λ)
        _ = ‖Λ‖ * ‖f‖ * ‖g‖ := (mul_assoc _ _ _).symm

omit [T2Space X] [MeasurableSpace X] [BorelSpace X] in
@[simp] lemma mulRight_apply (Λ : C(X, ℂ) →L[ℂ] ℂ) (f g : C(X, ℂ)) :
    mulRight Λ f g = Λ (f * g) := rfl

lemma tvMeasure_mulRight_le (Λ : C(X, ℂ) →L[ℂ] ℂ) (f : C(X, ℂ)) :
    tvMeasure (mulRight Λ f) ≤ ENNReal.ofReal ‖f‖ • tvMeasure Λ := by
  have : (ENNReal.ofReal ‖f‖ • tvMeasure Λ).Regular :=
    Measure.Regular.smul ENNReal.ofReal_ne_top
  have : IsFiniteMeasure (ENNReal.ofReal ‖f‖ • tvMeasure Λ) := by
    constructor
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  refine measure_le_of_nonneg_integral_le fun h hh => ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal (norm_nonneg f), smul_eq_mul,
    integral_tvMeasure_of_nonneg _ hh, integral_tvMeasure_of_nonneg _ hh]
  refine csSup_le (tvSet_nonempty (mulRight Λ f) hh) ?_
  rintro r ⟨g, hg, rfl⟩
  have hfg : ∀ x, ‖(f * g) x‖ ≤ (‖f‖ • h) x := fun x => by
    change ‖f x * g x‖ ≤ ‖f‖ * h x
    rw [norm_mul]
    exact mul_le_mul (ContinuousMap.norm_coe_le_norm f x) (hg x) (norm_nonneg _) (norm_nonneg f)
  calc ‖mulRight Λ f g‖ = ‖Λ (f * g)‖ := rfl
    _ ≤ tvVal Λ (‖f‖ • h) := norm_apply_le_tvVal Λ hfg
    _ = ‖f‖ * tvVal Λ h := tvVal_smul Λ (norm_nonneg f) hh

omit [T2Space X] in
lemma integrable_continuousMap_mul_Lp {ρ : Measure X} (g : C(X, ℂ)) (h : Lp ℂ 1 ρ) :
    Integrable (fun x => g x * (h : X → ℂ) x) ρ :=
  Integrable.mono' ((L1.integrable_coeFn h).norm.const_mul ‖g‖)
    (g.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable h))
    (Filter.Eventually.of_forall fun x => by
      change ‖g x * (h : X → ℂ) x‖ ≤ ‖g‖ * ‖(h : X → ℂ) x‖
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm g x) (norm_nonneg _))

noncomputable def smulLp {ρ : Measure X} (f : C(X, ℂ)) (h : Lp ℂ 1 ρ) : Lp ℂ 1 ρ :=
  (memLp_one_iff_integrable.mpr (integrable_continuousMap_mul_Lp f h)).toLp
    (fun x => f x * (h : X → ℂ) x)

omit [T2Space X] in
lemma coeFn_smulLp {ρ : Measure X} (f : C(X, ℂ)) (h : Lp ℂ 1 ρ) :
    (smulLp f h : X → ℂ) =ᵐ[ρ] fun x => f x * (h : X → ℂ) x :=
  MemLp.coeFn_toLp (memLp_one_iff_integrable.mpr (integrable_continuousMap_mul_Lp f h))

noncomputable def ofDensityFun (ρ : Measure X) (h : Lp ℂ 1 ρ) : C(X, ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun g => ∫ x, g x * (h : X → ℂ) x ∂ρ
      map_add' := fun g₁ g₂ => by
        have heq : (fun x => (g₁ + g₂) x * (h : X → ℂ) x) =
            fun x => g₁ x * (h : X → ℂ) x + g₂ x * (h : X → ℂ) x := by
          ext x; simp [add_mul]
        rw [heq, integral_add (integrable_continuousMap_mul_Lp g₁ h) (integrable_continuousMap_mul_Lp g₂ h)]
      map_smul' := fun c g => by
        have heq : (fun x => (c • g) x * (h : X → ℂ) x) =
            fun x => c • (g x * (h : X → ℂ) x) := by
          ext x; simp [mul_assoc]
        rw [heq, integral_smul]; rfl }
    ‖h‖ fun g => by
      calc ‖∫ x, g x * (h : X → ℂ) x ∂ρ‖
          ≤ ∫ x, ‖g x * (h : X → ℂ) x‖ ∂ρ := norm_integral_le_integral_norm _
        _ ≤ ∫ x, ‖g‖ * ‖(h : X → ℂ) x‖ ∂ρ := by
            refine integral_mono (integrable_continuousMap_mul_Lp g h).norm
              ((L1.integrable_coeFn h).norm.const_mul ‖g‖) fun x => ?_
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm g x) (norm_nonneg _)
        _ = ‖g‖ * ∫ x, ‖(h : X → ℂ) x‖ ∂ρ := integral_const_mul _ _
        _ = ‖h‖ * ‖g‖ := by rw [← L1.norm_eq_integral_norm h, mul_comm]

omit [T2Space X] in
lemma norm_ofDensityFun_le (ρ : Measure X) (h : Lp ℂ 1 ρ) : ‖ofDensityFun ρ h‖ ≤ ‖h‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg h) _

noncomputable def ofDensity (ρ : Measure X) : Lp ℂ 1 ρ →L[ℂ] (C(X, ℂ) →L[ℂ] ℂ) :=
  LinearMap.mkContinuous
    { toFun := ofDensityFun ρ
      map_add' := fun h₁ h₂ => by
        ext g
        change ∫ x, g x * ((h₁ + h₂ : Lp ℂ 1 ρ) : X → ℂ) x ∂ρ =
          (∫ x, g x * (h₁ : X → ℂ) x ∂ρ) + (∫ x, g x * (h₂ : X → ℂ) x ∂ρ)
        rw [← integral_add (integrable_continuousMap_mul_Lp g h₁) (integrable_continuousMap_mul_Lp g h₂)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add h₁ h₂] with x hx
        rw [hx, Pi.add_apply, mul_add]
      map_smul' := fun c h => by
        ext g
        change ∫ x, g x * ((c • h : Lp ℂ 1 ρ) : X → ℂ) x ∂ρ =
          c * ∫ x, g x * (h : X → ℂ) x ∂ρ
        rw [← smul_eq_mul, ← integral_smul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c h] with x hx
        rw [hx, Pi.smul_apply, smul_eq_mul, smul_eq_mul]; ring }
    1 fun h => by
      rw [one_mul]
      exact norm_ofDensityFun_le ρ h

omit [T2Space X] in
@[simp] lemma ofDensity_apply (ρ : Measure X) (h : Lp ℂ 1 ρ) (g : C(X, ℂ)) :
    ofDensity ρ h g = ∫ x, g x * (h : X → ℂ) x ∂ρ := rfl

omit [T2Space X] in
lemma ofDensity_smulLp (ρ : Measure X) (f : C(X, ℂ)) (h : Lp ℂ 1 ρ) :
    ofDensity ρ (smulLp f h) = mulRight (ofDensity ρ h) f := by
  ext g
  simp only [ofDensity_apply, mulRight_apply]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_smulLp f h] with x hx
  rw [hx, ContinuousMap.mul_apply]; ring

noncomputable def clampUnit (z : ℂ) : ℂ := ((max 1 ‖z‖)⁻¹ : ℝ) • z

lemma continuous_clampUnit : Continuous clampUnit := by
  show Continuous fun z : ℂ => ((max 1 ‖z‖)⁻¹ : ℝ) • z
  exact (Continuous.inv₀
    ((continuous_const : Continuous fun _ : ℂ => (1 : ℝ)).max continuous_norm)
    fun z => by linarith [le_max_left (1 : ℝ) ‖z‖]).smul continuous_id

lemma norm_clampUnit_le_one (z : ℂ) : ‖clampUnit z‖ ≤ 1 := by
  unfold clampUnit
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith [le_max_left (1 : ℝ) ‖z‖])),
    inv_mul_le_iff₀ (by linarith [le_max_left (1 : ℝ) ‖z‖]), mul_one]
  exact le_max_right 1 ‖z‖

lemma norm_clampUnit_sub_le (z w : ℂ) (hw : ‖w‖ ≤ 1) :
    ‖clampUnit z - w‖ ≤ 2 * ‖z - w‖ := by
  have h1 : ‖clampUnit z - z‖ ≤ ‖z - w‖ := by
    by_cases hz : ‖z‖ ≤ 1
    · have hcl : clampUnit z = z := by
        unfold clampUnit; rw [max_eq_left hz]; simp
      rw [hcl, sub_self, norm_zero]; exact norm_nonneg _
    · push Not at hz
      have hmax : max 1 ‖z‖ = ‖z‖ := max_eq_right hz.le
      have hdiff : clampUnit z - z = (‖z‖⁻¹ - 1) • z := by
        unfold clampUnit; rw [hmax, sub_smul, one_smul]
      rw [hdiff, norm_smul, Real.norm_eq_abs]
      have hlt : ‖z‖⁻¹ < 1 := (inv_lt_one_iff₀).mpr (Or.inr hz)
      rw [abs_of_neg (sub_neg.mpr hlt), neg_sub, sub_mul, one_mul, inv_mul_cancel₀ (by linarith)]
      have htr : ‖z‖ - ‖w‖ ≤ ‖z - w‖ := norm_sub_norm_le z w
      linarith
  calc ‖clampUnit z - w‖ = ‖(clampUnit z - z) + (z - w)‖ := by ring_nf
    _ ≤ ‖clampUnit z - z‖ + ‖z - w‖ := norm_add_le _ _
    _ ≤ ‖z - w‖ + ‖z - w‖ := add_le_add h1 le_rfl
    _ = 2 * ‖z - w‖ := by ring

lemma norm_ofDensity {ρ : Measure X} [ρ.Regular] [IsFiniteMeasure ρ] (h : Lp ℂ 1 ρ) :
    ‖ofDensity ρ h‖ = ‖h‖ := by
  apply le_antisymm
  · exact norm_ofDensityFun_le ρ h
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    let ν : Measure X := ρ.withDensity (fun x => ‖(h : X → ℂ) x‖ₑ)
    have : IsFiniteMeasure ν := by
      constructor
      rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
      exact (L1.integrable_coeFn h).2
    have : ν.Regular := regular_withDensity
    have : ν.WeaklyRegular := inferInstance
    let u : X → ℂ := fun x => if (h : X → ℂ) x = 0 then 0 else star ((h : X → ℂ) x) / (‖(h : X → ℂ) x‖ : ℂ)
    have hu_norm : ∀ x, ‖u x‖ ≤ 1 := fun x => by
      dsimp only [u]
      split_ifs with hx
      · simp
      · rw [norm_div, norm_star, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
          div_self (norm_ne_zero_iff.mpr hx)]
    have hu_mul : ∀ x, u x * (h : X → ℂ) x = (‖(h : X → ℂ) x‖ : ℂ) := fun x => by
      dsimp only [u]
      split_ifs with hx
      · simp [hx]
      · have hnz : (‖(h : X → ℂ) x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx)
        rw [div_mul_eq_mul_div, Complex.star_def, Complex.conj_mul', div_eq_iff hnz]
        ring
    let phase : ℂ → ℂ := fun z => if z = 0 then 0 else star z / (‖z‖ : ℂ)
    have hphase_meas : Measurable phase :=
      Measurable.ite (measurableSet_singleton 0) measurable_const
        (continuous_star.measurable.div (Complex.continuous_ofReal.measurable.comp continuous_norm.measurable))
    have hu_ae_ρ : AEStronglyMeasurable u ρ :=
      (hphase_meas.comp_aemeasurable (Lp.aestronglyMeasurable h).aemeasurable).aestronglyMeasurable
    have hu_meas : AEStronglyMeasurable u ν :=
      hu_ae_ρ.mono_ac (withDensity_absolutelyContinuous _ _)
    have hu_int : Integrable u ν :=
      Integrable.mono' (integrable_const (1 : ℝ)) hu_meas (Filter.Eventually.of_forall hu_norm)
    obtain ⟨gB, hg_int, _⟩ := hu_int.exists_boundedContinuous_integral_sub_le (ε := ε / 2) (by linarith)
    let g : C(X, ℂ) := ⟨fun x => clampUnit (gB x), continuous_clampUnit.comp gB.continuous⟩
    have hg_norm : ‖g‖ ≤ 1 := by
      rw [ContinuousMap.norm_le _ zero_le_one]
      intro x; exact norm_clampUnit_le_one _
    have hdiff : ‖ofDensity ρ h g - ((‖h‖ : ℝ) : ℂ)‖ ≤ ε := by
      rw [ofDensity_apply]
      have hnorm_eq : ((‖h‖ : ℝ) : ℂ) = ∫ x, u x * (h : X → ℂ) x ∂ρ := by
        simp_rw [hu_mul]
        change Complex.ofRealCLM ‖h‖ = ∫ x, Complex.ofRealCLM ‖(h : X → ℂ) x‖ ∂ρ
        rw [Complex.ofRealCLM.integral_comp_comm (L1.integrable_coeFn h).norm,
          L1.norm_eq_integral_norm h]
      rw [hnorm_eq, ← integral_sub (integrable_continuousMap_mul_Lp g h) (by
        have heq : (fun x => u x * (h : X → ℂ) x) = fun x => Complex.ofRealCLM ‖(h : X → ℂ) x‖ := funext hu_mul
        rw [heq]; exact Complex.ofRealCLM.integrable_comp (L1.integrable_coeFn h).norm)]
      have hdom_int : Integrable (fun x => 2 * (‖gB x - u x‖ * ‖(h : X → ℂ) x‖)) ρ := by
        have h1 : Integrable (fun x => ‖gB x - u x‖ * ‖(h : X → ℂ) x‖) ρ := by
          have hae : AEStronglyMeasurable (fun x => ‖gB x - u x‖) ρ :=
            (gB.continuous.aestronglyMeasurable.sub hu_ae_ρ).norm
          refine Integrable.mono' ((L1.integrable_coeFn h).norm.const_mul (‖gB‖ + 1))
            (hae.mul (Lp.aestronglyMeasurable h).norm) (Filter.Eventually.of_forall fun x => ?_)
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          calc ‖gB x - u x‖ ≤ ‖gB x‖ + ‖u x‖ := norm_sub_le _ _
            _ ≤ ‖gB‖ + 1 := add_le_add (gB.norm_coe_le_norm x) (hu_norm x)
        exact h1.const_mul 2
      have hsub_int : Integrable (fun x => g x * (h : X → ℂ) x - u x * (h : X → ℂ) x) ρ := by
        refine (integrable_continuousMap_mul_Lp g h).sub ?_
        have heq : (fun x => u x * (h : X → ℂ) x) = fun x => Complex.ofRealCLM ‖(h : X → ℂ) x‖ := funext hu_mul
        rw [heq]; exact Complex.ofRealCLM.integrable_comp (L1.integrable_coeFn h).norm
      have hν_int : ∫ x, ‖gB x - u x‖ * ‖(h : X → ℂ) x‖ ∂ρ = ∫ x, ‖u x - gB x‖ ∂ν := by
        have hwd := integral_withDensity_eq_integral_toReal_smul₀ (μ := ρ)
          (f := fun x => ‖(h : X → ℂ) x‖ₑ) (Lp.aestronglyMeasurable h).enorm
          (Filter.Eventually.of_forall fun _ => enorm_lt_top) (fun x => ‖u x - gB x‖)
        rw [hwd]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        simp only [smul_eq_mul, toReal_enorm, norm_sub_rev, mul_comm]
      calc ‖∫ x, (g x * (h : X → ℂ) x - u x * (h : X → ℂ) x) ∂ρ‖
          ≤ ∫ x, ‖g x * (h : X → ℂ) x - u x * (h : X → ℂ) x‖ ∂ρ := norm_integral_le_integral_norm _
        _ ≤ ∫ x, 2 * (‖gB x - u x‖ * ‖(h : X → ℂ) x‖) ∂ρ := by
            refine integral_mono hsub_int.norm hdom_int fun x => ?_
            rw [← sub_mul, norm_mul]
            calc ‖g x - u x‖ * ‖(h : X → ℂ) x‖
                ≤ (2 * ‖gB x - u x‖) * ‖(h : X → ℂ) x‖ :=
                  mul_le_mul_of_nonneg_right (norm_clampUnit_sub_le (gB x) (u x) (hu_norm x)) (norm_nonneg _)
              _ = 2 * (‖gB x - u x‖ * ‖(h : X → ℂ) x‖) := by ring
        _ = 2 * ∫ x, ‖gB x - u x‖ * ‖(h : X → ℂ) x‖ ∂ρ := integral_const_mul _ _
        _ = 2 * ∫ x, ‖u x - gB x‖ ∂ν := by rw [hν_int]
        _ ≤ 2 * (ε / 2) := mul_le_mul_of_nonneg_left hg_int (by norm_num)
        _ = ε := by ring
    have hnorm_ge : ‖h‖ - ε ≤ ‖ofDensity ρ h g‖ := by
      have htr : ‖((‖h‖ : ℝ) : ℂ)‖ - ‖ofDensity ρ h g‖ ≤ ‖ofDensity ρ h g - ((‖h‖ : ℝ) : ℂ)‖ := by
        rw [norm_sub_rev]; exact norm_sub_norm_le _ _
      rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg h)] at htr
      linarith
    have hle_op : ‖ofDensity ρ h g‖ ≤ ‖ofDensity ρ h‖ := by
      calc ‖ofDensity ρ h g‖ ≤ ‖ofDensity ρ h‖ * ‖g‖ := (ofDensity ρ h).le_opNorm g
        _ ≤ ‖ofDensity ρ h‖ * 1 := mul_le_mul_of_nonneg_left hg_norm (norm_nonneg _)
        _ = ‖ofDensity ρ h‖ := mul_one _
    linarith

lemma tvMeasure_ofDensity {ρ : Measure X} [ρ.Regular] [IsFiniteMeasure ρ] (h : Lp ℂ 1 ρ) :
    tvMeasure (ofDensity ρ h) = ρ.withDensity (fun x => ‖(h : X → ℂ) x‖ₑ) := by
  let ν : Measure X := ρ.withDensity (fun x => ‖(h : X → ℂ) x‖ₑ)
  have : IsFiniteMeasure ν := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    exact (L1.integrable_coeFn h).2
  have : ν.Regular := regular_withDensity
  have hle : tvMeasure (ofDensity ρ h) ≤ ν := by
    refine measure_le_of_nonneg_integral_le fun f hf => ?_
    rw [integral_tvMeasure_of_nonneg _ hf]
    have hν_int : ∫ x, f x ∂ν = ∫ x, ‖(h : X → ℂ) x‖ * f x ∂ρ := by
      have hwd := integral_withDensity_eq_integral_toReal_smul₀ (μ := ρ)
        (f := fun x => ‖(h : X → ℂ) x‖ₑ) (Lp.aestronglyMeasurable h).enorm
        (Filter.Eventually.of_forall fun _ => enorm_lt_top) (fun x => f x)
      rw [hwd]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only [smul_eq_mul, toReal_enorm]
    rw [hν_int]
    refine csSup_le (tvSet_nonempty (ofDensity ρ h) hf) ?_
    rintro r ⟨g, hg, rfl⟩
    have hdom : Integrable (fun x => ‖(h : X → ℂ) x‖ * f x) ρ := by
      refine Integrable.mono' ((L1.integrable_coeFn h).norm.const_mul ‖f‖)
        ((Lp.aestronglyMeasurable h).norm.mul f.continuous.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (hf x)), mul_comm]
      exact mul_le_mul_of_nonneg_right ((le_abs_self (f x)).trans (ContinuousMap.norm_coe_le_norm f x)) (norm_nonneg _)
    calc ‖ofDensity ρ h g‖ = ‖∫ x, g x * (h : X → ℂ) x ∂ρ‖ := rfl
      _ ≤ ∫ x, ‖g x * (h : X → ℂ) x‖ ∂ρ := norm_integral_le_integral_norm _
      _ ≤ ∫ x, ‖(h : X → ℂ) x‖ * f x ∂ρ := by
          refine integral_mono (integrable_continuousMap_mul_Lp g h).norm hdom fun x => ?_
          rw [norm_mul, mul_comm]
          exact mul_le_mul_of_nonneg_left (hg x) (norm_nonneg _)
  have huniv : tvMeasure (ofDensity ρ h) Set.univ = ν Set.univ := by
    rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _),
      tvMeasure_univ_toReal, norm_ofDensity]
    have h1 : (ν Set.univ).toReal = ∫ x, ‖(h : X → ℂ) x‖ ∂ρ := by
      rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
        ← integral_norm_eq_lintegral_enorm (Lp.aestronglyMeasurable h)]
    rw [h1, L1.norm_eq_integral_norm h]
  exact eq_of_le_of_univ_eq hle huniv

noncomputable def compFun (η : Measure X) (Λ : C(X, ℂ) →L[ℂ] ℂ) (x : X) : ℂ :=
  (((tvMeasure Λ).rnDeriv η x).toReal : ℂ) * density Λ x

lemma ae_norm_compFun (η : Measure X) [IsFiniteMeasure η] (Λ : C(X, ℂ) →L[ℂ] ℂ) :
    ∀ᵐ x ∂η, ‖compFun η Λ x‖ = ((tvMeasure Λ).rnDeriv η x).toReal := by
  have h1 := Measure.ae_rnDeriv_ne_zero_imp_of_ae (μ := tvMeasure Λ) η (ae_norm_density_eq_one Λ)
  filter_upwards [h1] with x hx
  dsimp only [compFun]
  by_cases h0 : (tvMeasure Λ).rnDeriv η x = 0
  · simp [h0]
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg, hx h0, mul_one]

lemma integrable_compFun (η : Measure X) [IsFiniteMeasure η] (Λ : C(X, ℂ) →L[ℂ] ℂ) :
    Integrable (compFun η Λ) η := by
  have hmeas : AEStronglyMeasurable (compFun η Λ) η :=
    (Complex.continuous_ofReal.measurable.comp
      (Measure.measurable_rnDeriv (tvMeasure Λ) η).ennreal_toReal).aestronglyMeasurable.mul
      (measurable_density Λ).aestronglyMeasurable
  have hrn_int : Integrable (fun x => ((tvMeasure Λ).rnDeriv η x).toReal) η := by
    simpa [IntegrableOn] using Measure.integrableOn_toReal_rnDeriv (μ := tvMeasure Λ) (ν := η)
      (s := Set.univ) (measure_ne_top _ _)
  refine Integrable.mono' hrn_int hmeas ?_
  filter_upwards [ae_norm_compFun η Λ] with x hx
  exact hx.le

noncomputable def compVal (η : Measure X) [IsFiniteMeasure η] (Λ : C(X, ℂ) →L[ℂ] ℂ) : Lp ℂ 1 η :=
  (memLp_one_iff_integrable.mpr (integrable_compFun η Λ)).toLp (compFun η Λ)

lemma coeFn_compVal (η : Measure X) [IsFiniteMeasure η] (Λ : C(X, ℂ) →L[ℂ] ℂ) :
    (compVal η Λ : X → ℂ) =ᵐ[η] compFun η Λ :=
  MemLp.coeFn_toLp _

lemma norm_compVal_eq (η : Measure X) [IsFiniteMeasure η] (Λ : C(X, ℂ) →L[ℂ] ℂ) :
    ‖compVal η Λ‖ = ((η.withDensity ((tvMeasure Λ).rnDeriv η)) Set.univ).toReal := by
  rw [L1.norm_eq_integral_norm]
  have h1 : ∫ x, ‖(compVal η Λ : X → ℂ) x‖ ∂η = ∫ x, ((tvMeasure Λ).rnDeriv η x).toReal ∂η := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_compVal η Λ, ae_norm_compFun η Λ] with x hx1 hx2
    rw [hx1, hx2]
  rw [h1, ← setIntegral_univ, Measure.setIntegral_toReal_rnDeriv_eq_withDensity]
  rfl

lemma norm_compVal_le (η : Measure X) [IsFiniteMeasure η] (Λ : C(X, ℂ) →L[ℂ] ℂ) :
    ‖compVal η Λ‖ ≤ ‖Λ‖ := by
  rw [norm_compVal_eq, ← tvMeasure_univ_toReal Λ]
  exact (ENNReal.toReal_le_toReal
    (ne_top_of_le_ne_top (measure_ne_top _ _) (Measure.withDensity_rnDeriv_le _ _ Set.univ))
    (measure_ne_top _ _)).mpr (Measure.withDensity_rnDeriv_le _ _ Set.univ)

lemma tvMeasure_sub_ofDensity_compVal_le (η : Measure X) [IsFiniteMeasure η]
    (Λ : C(X, ℂ) →L[ℂ] ℂ) :
    tvMeasure (Λ - ofDensity η (compVal η Λ)) ≤ (tvMeasure Λ).singularPart η := by
  have : ((tvMeasure Λ).singularPart η).Regular := regular_singularPart
  have : IsFiniteMeasure ((tvMeasure Λ).singularPart η) :=
    isFiniteMeasure_of_le (tvMeasure Λ) (Measure.singularPart_le _ _)
  have hsub_apply : ∀ g : C(X, ℂ),
      (Λ - ofDensity η (compVal η Λ)) g =
        ∫ x, g x * density Λ x ∂((tvMeasure Λ).singularPart η) := by
    intro g
    have hof : ofDensity η (compVal η Λ) g =
        ∫ x, g x * density Λ x ∂(η.withDensity ((tvMeasure Λ).rnDeriv η)) := by
      simp only [ofDensity_apply]
      rw [integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv _ _)
        (Measure.rnDeriv_lt_top _ _)]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_compVal η Λ] with x hx
      rw [hx]
      dsimp only [compFun]
      rw [Complex.real_smul]; ring
    have hprod_int : ∀ ν : Measure X, ν ≤ tvMeasure Λ →
        Integrable (fun x => g x * density Λ x) ν := fun ν hν => by
      have : IsFiniteMeasure ν := isFiniteMeasure_of_le (tvMeasure Λ) hν
      refine Integrable.mono' (integrable_const (‖g‖ * 2))
        (g.continuous.aestronglyMeasurable.mul (measurable_density Λ).aestronglyMeasurable) ?_
      filter_upwards [hν.absolutelyContinuous (ae_norm_density_le_two Λ)] with x hx
      rw [norm_mul]
      exact mul_le_mul (ContinuousMap.norm_coe_le_norm g x) hx (norm_nonneg _) (norm_nonneg g)
    have hdecomp := Measure.haveLebesgueDecomposition_add (tvMeasure Λ) η
    have hΛg : Λ g = (∫ x, g x * density Λ x ∂((tvMeasure Λ).singularPart η)) +
        (∫ x, g x * density Λ x ∂(η.withDensity ((tvMeasure Λ).rnDeriv η))) := by
      rw [apply_eq_integral_density Λ g]
      conv_lhs => rw [hdecomp]
      exact integral_add_measure
        (hprod_int _ (Measure.singularPart_le _ _))
        (hprod_int _ (Measure.withDensity_rnDeriv_le _ _))
    change Λ g - ofDensity η (compVal η Λ) g = _
    rw [hΛg, hof]; ring
  refine measure_le_of_nonneg_integral_le fun f hf => ?_
  rw [integral_tvMeasure_of_nonneg _ hf]
  refine csSup_le (tvSet_nonempty _ hf) ?_
  rintro r ⟨g, hg, rfl⟩
  rw [hsub_apply g]
  have hsing_le : (tvMeasure Λ).singularPart η ≤ tvMeasure Λ := Measure.singularPart_le _ _
  have hint_g : Integrable (fun x => g x * density Λ x) ((tvMeasure Λ).singularPart η) := by
    refine Integrable.mono' (integrable_const (‖g‖ * 2))
      (g.continuous.aestronglyMeasurable.mul (measurable_density Λ).aestronglyMeasurable) ?_
    filter_upwards [hsing_le.absolutelyContinuous (ae_norm_density_le_two Λ)] with x hx
    rw [norm_mul]
    exact mul_le_mul (ContinuousMap.norm_coe_le_norm g x) hx (norm_nonneg _) (norm_nonneg g)
  have hint_f : Integrable f ((tvMeasure Λ).singularPart η) :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc ‖∫ x, g x * density Λ x ∂((tvMeasure Λ).singularPart η)‖
      ≤ ∫ x, ‖g x * density Λ x‖ ∂((tvMeasure Λ).singularPart η) := norm_integral_le_integral_norm _
    _ ≤ ∫ x, f x ∂((tvMeasure Λ).singularPart η) := by
        refine integral_mono_ae hint_g.norm hint_f ?_
        filter_upwards [hsing_le.absolutelyContinuous (ae_norm_density_le_one Λ)] with x hx
        rw [norm_mul]
        calc ‖g x‖ * ‖density Λ x‖ ≤ f x * 1 := mul_le_mul (hg x) hx (norm_nonneg _) (hf x)
          _ = f x := mul_one _

lemma tvMeasure_sub_ofDensity_compVal_mutuallySingular (η : Measure X) [IsFiniteMeasure η]
    (Λ : C(X, ℂ) →L[ℂ] ℂ) :
    tvMeasure (Λ - ofDensity η (compVal η Λ)) ⟂ₘ η :=
  (Measure.mutuallySingular_singularPart (tvMeasure Λ) η).mono
    (tvMeasure_sub_ofDensity_compVal_le η Λ) le_rfl

lemma eq_compVal_of_mutuallySingular {η : Measure X} [η.Regular] [IsFiniteMeasure η]
    {Λ : C(X, ℂ) →L[ℂ] ℂ} {h : Lp ℂ 1 η}
    (hms : tvMeasure (Λ - ofDensity η h) ⟂ₘ η) :
    h = compVal η Λ := by
  have hdiff : ofDensity η (h - compVal η Λ) =
      (Λ - ofDensity η (compVal η Λ)) - (Λ - ofDensity η h) := by
    rw [map_sub]; abel
  have hms_diff : tvMeasure (ofDensity η (h - compVal η Λ)) ⟂ₘ η := by
    rw [hdiff]
    exact ((tvMeasure_sub_ofDensity_compVal_mutuallySingular η Λ).add_left hms).mono
      (tvMeasure_sub_le _ _) le_rfl
  have hac_diff : tvMeasure (ofDensity η (h - compVal η Λ)) ≪ η := by
    rw [tvMeasure_ofDensity]
    exact withDensity_absolutelyContinuous _ _
  have hzero := Measure.eq_zero_of_absolutelyContinuous_of_mutuallySingular hac_diff hms_diff
  have hnorm0 : ‖h - compVal η Λ‖ = 0 := by
    rw [← norm_ofDensity, ← tvMeasure_univ_toReal, hzero]; simp
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

noncomputable def comp (η : Measure X) [η.Regular] [IsFiniteMeasure η] :
    (C(X, ℂ) →L[ℂ] ℂ) →L[ℂ] Lp ℂ 1 η :=
  LinearMap.mkContinuous
    { toFun := compVal η
      map_add' := fun Λ₁ Λ₂ => by
        symm
        refine eq_compVal_of_mutuallySingular ?_
        have heq : (Λ₁ + Λ₂) - ofDensity η (compVal η Λ₁ + compVal η Λ₂) =
            (Λ₁ - ofDensity η (compVal η Λ₁)) + (Λ₂ - ofDensity η (compVal η Λ₂)) := by
          rw [map_add]; abel
        rw [heq]
        exact ((tvMeasure_sub_ofDensity_compVal_mutuallySingular η Λ₁).add_left
          (tvMeasure_sub_ofDensity_compVal_mutuallySingular η Λ₂)).mono (tvMeasure_add_le _ _) le_rfl
      map_smul' := fun c Λ => by
        symm
        refine eq_compVal_of_mutuallySingular ?_
        simp only [RingHom.id_apply]
        have heq : c • Λ - ofDensity η (c • compVal η Λ) = c • (Λ - ofDensity η (compVal η Λ)) := by
          rw [map_smul, smul_sub]
        rw [heq]
        exact ((tvMeasure_sub_ofDensity_compVal_mutuallySingular η Λ).smul (ENNReal.ofReal ‖c‖)).mono
          (tvMeasure_smul_le c _) le_rfl }
    1 fun Λ => by rw [one_mul]; exact norm_compVal_le η Λ

lemma comp_eq_compVal (η : Measure X) [η.Regular] [IsFiniteMeasure η] (Λ : C(X, ℂ) →L[ℂ] ℂ) :
    comp η Λ = compVal η Λ := rfl

lemma norm_comp_le (η : Measure X) [η.Regular] [IsFiniteMeasure η] (Λ : C(X, ℂ) →L[ℂ] ℂ) :
    ‖comp η Λ‖ ≤ ‖Λ‖ := norm_compVal_le η Λ

lemma comp_mulRight (η : Measure X) [η.Regular] [IsFiniteMeasure η]
    (Λ : C(X, ℂ) →L[ℂ] ℂ) (f : C(X, ℂ)) :
    comp η (mulRight Λ f) = smulLp f (comp η Λ) := by
  symm
  refine eq_compVal_of_mutuallySingular ?_
  have heq : mulRight Λ f - ofDensity η (smulLp f (comp η Λ)) =
      mulRight (Λ - ofDensity η (compVal η Λ)) f := by
    rw [ofDensity_smulLp]
    ext g; simp [mulRight_apply, comp_eq_compVal]
  rw [heq]
  exact ((tvMeasure_sub_ofDensity_compVal_mutuallySingular η Λ).smul (ENNReal.ofReal ‖f‖)).mono
    (tvMeasure_mulRight_le _ f) le_rfl

lemma comp_ofDensity_self (η : Measure X) [η.Regular] [IsFiniteMeasure η] (h : Lp ℂ 1 η) :
    comp η (ofDensity η h) = h := by
  symm
  refine eq_compVal_of_mutuallySingular ?_
  rw [sub_self, tvMeasure_zero]
  exact Measure.MutuallySingular.zero_left

lemma comp_ofDensity_of_mutuallySingular {η η' : Measure X} [η.Regular] [IsFiniteMeasure η]
    [η'.Regular] [IsFiniteMeasure η'] (h : Lp ℂ 1 η') (hms : η' ⟂ₘ η) :
    comp η (ofDensity η' h) = 0 := by
  symm
  refine eq_compVal_of_mutuallySingular ?_
  rw [map_zero, sub_zero, tvMeasure_ofDensity]
  exact hms.mono_ac (withDensity_absolutelyContinuous _ _) Measure.AbsolutelyContinuous.rfl

lemma comp_eq_zero_iff_mutuallySingular (η : Measure X) [η.Regular] [IsFiniteMeasure η]
    (Λ : C(X, ℂ) →L[ℂ] ℂ) :
    comp η Λ = 0 ↔ tvMeasure Λ ⟂ₘ η := by
  constructor
  · intro h0
    have h := tvMeasure_sub_ofDensity_compVal_mutuallySingular η Λ
    rw [← comp_eq_compVal, h0, map_zero, sub_zero] at h
    exact h
  · intro hms
    symm
    refine eq_compVal_of_mutuallySingular ?_
    rw [map_zero, sub_zero]
    exact hms

omit [TopologicalSpace X] [CompactSpace X] [T2Space X] [BorelSpace X] in
lemma exists_pairwiseDisjoint_of_pairwise_mutuallySingular {ι : Type*}
    (η : ι → Measure X) (hpair : Pairwise fun i j => η i ⟂ₘ η j) (s : Finset ι) :
    ∃ B : ι → Set X, (∀ i, MeasurableSet (B i)) ∧
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (B i) (B j)) ∧
      (∀ i ∈ s, η i (B i)ᶜ = 0) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => ∅, fun _ => MeasurableSet.empty,
      fun _ h => False.elim (Finset.notMem_empty _ h),
      fun _ h => False.elim (Finset.notMem_empty _ h)⟩
  | insert a s ha ih =>
    obtain ⟨B, hBm, hBd, hB0⟩ := ih
    let sep : ι → Set X := fun j =>
      if h : a = j then Set.univ else (hpair h).nullSetᶜ
    have hsepm : ∀ j, MeasurableSet (sep j) := fun j => by
      dsimp only [sep]; split_ifs with h
      · exact MeasurableSet.univ
      · exact (hpair h).measurableSet_nullSet.compl
    let D : Set X := ⋂ j ∈ s, sep j
    have hDm : MeasurableSet D := MeasurableSet.biInter s.countable_toSet fun j _ => hsepm j
    have hηa_Dc : η a Dᶜ = 0 := by
      rw [show Dᶜ = ⋃ j ∈ (↑s : Set ι), (sep j)ᶜ by
        ext x; simp [D]]
      refine (measure_biUnion_null_iff s.countable_toSet).mpr fun j hj => ?_
      have haj : a ≠ j := fun h => ha (h ▸ hj)
      dsimp only [sep]
      rw [dif_neg haj, compl_compl]
      exact (hpair haj).measure_nullSet
    have hηj_D : ∀ j ∈ s, η j D = 0 := fun j hj => by
      have haj : a ≠ j := fun h => ha (h ▸ hj)
      have hsub : D ⊆ (hpair haj).nullSetᶜ := by
        intro x hx
        have h1 := Set.mem_iInter₂.mp hx j hj
        dsimp only [sep] at h1
        rwa [dif_neg haj] at h1
      exact measure_mono_null hsub (hpair haj).measure_compl_nullSet
    let B' : ι → Set X := fun i => if i = a then D else B i \ D
    refine ⟨B', fun i => by dsimp only [B']; split_ifs; exacts [hDm, (hBm i).diff hDm], ?_, ?_⟩
    · intro i hi j hj hij
      rcases Finset.mem_insert.mp hi with rfl | his <;>
        rcases Finset.mem_insert.mp hj with rfl | hjs
      · exact False.elim (hij rfl)
      · have hja : j ≠ i := hij.symm
        simp only [B', ↓reduceIte, hja]
        exact disjoint_sdiff_self_right
      · simp only [B', ↓reduceIte, hij]
        exact disjoint_sdiff_self_left
      · have hia : i ≠ a := fun h => ha (h ▸ his)
        have hja : j ≠ a := fun h => ha (h ▸ hjs)
        simp only [B', hia, hja, ↓reduceIte]
        exact (hBd i his j hjs hij).mono Set.sdiff_subset Set.sdiff_subset
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | his
      · simp only [B', ↓reduceIte]
        exact hηa_Dc
      · have hia : i ≠ a := fun h => ha (h ▸ his)
        simp only [B', hia, ↓reduceIte]
        have hsub : (B i \ D)ᶜ ⊆ (B i)ᶜ ∪ D := by
          intro x hx
          by_cases hxD : x ∈ D
          · exact Or.inr hxD
          · exact Or.inl fun hxB => hx ⟨hxB, hxD⟩
        exact measure_mono_null hsub (measure_union_null (hB0 i his) (hηj_D i his))

lemma sum_norm_comp_le {ι : Type*} (η : ι → Measure X)
    [∀ i, (η i).Regular] [∀ i, IsFiniteMeasure (η i)]
    (hpair : Pairwise fun i j => η i ⟂ₘ η j)
    (Λ : C(X, ℂ) →L[ℂ] ℂ) (s : Finset ι) :
    ∑ i ∈ s, ‖comp (η i) Λ‖ ≤ ‖Λ‖ := by
  classical
  obtain ⟨B, hBm, hBd, hB0⟩ := exists_pairwiseDisjoint_of_pairwise_mutuallySingular η hpair s
  have hterm : ∀ i ∈ s,
      (η i).withDensity ((tvMeasure Λ).rnDeriv (η i)) Set.univ ≤ tvMeasure Λ (B i) := by
    intro i hi
    have hcomp0 : (η i).withDensity ((tvMeasure Λ).rnDeriv (η i)) (B i)ᶜ = 0 :=
      withDensity_absolutelyContinuous _ _ (hB0 i hi)
    have hcov : Set.univ ⊆ B i ∪ (B i)ᶜ := fun x _ => by
      by_cases hx : x ∈ B i
      · exact Or.inl hx
      · exact Or.inr hx
    calc (η i).withDensity ((tvMeasure Λ).rnDeriv (η i)) Set.univ
        ≤ (η i).withDensity ((tvMeasure Λ).rnDeriv (η i)) (B i ∪ (B i)ᶜ) := measure_mono hcov
      _ ≤ (η i).withDensity ((tvMeasure Λ).rnDeriv (η i)) (B i) +
            (η i).withDensity ((tvMeasure Λ).rnDeriv (η i)) (B i)ᶜ := measure_union_le _ _
      _ = (η i).withDensity ((tvMeasure Λ).rnDeriv (η i)) (B i) := by rw [hcomp0, add_zero]
      _ ≤ tvMeasure Λ (B i) := Measure.withDensity_rnDeriv_le _ _ (B i)
  have hsum_enn : ∑ i ∈ s, (η i).withDensity ((tvMeasure Λ).rnDeriv (η i)) Set.univ ≤
      tvMeasure Λ Set.univ := by
    calc ∑ i ∈ s, (η i).withDensity ((tvMeasure Λ).rnDeriv (η i)) Set.univ
        ≤ ∑ i ∈ s, tvMeasure Λ (B i) := Finset.sum_le_sum hterm
      _ = tvMeasure Λ (⋃ i ∈ s, B i) := by
          symm
          exact measure_biUnion_finset (fun i hi j hj hij => hBd i hi j hj hij) (fun i _ => hBm i)
      _ ≤ tvMeasure Λ Set.univ := measure_mono (Set.subset_univ _)
  rw [← tvMeasure_univ_toReal Λ]
  have hfin_i : ∀ i ∈ s, (η i).withDensity ((tvMeasure Λ).rnDeriv (η i)) Set.univ ≠ ⊤ := fun i _ =>
    ne_top_of_le_ne_top (measure_ne_top _ _) (Measure.withDensity_rnDeriv_le _ _ Set.univ)
  have heq_sum : ∑ i ∈ s, ‖comp (η i) Λ‖ =
      (∑ i ∈ s, (η i).withDensity ((tvMeasure Λ).rnDeriv (η i)) Set.univ).toReal := by
    rw [ENNReal.toReal_sum hfin_i]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact norm_compVal_eq (η i) Λ
  rw [heq_sum]
  exact (ENNReal.toReal_le_toReal
    (ne_top_of_le_ne_top (measure_ne_top _ _) hsum_enn) (measure_ne_top _ _)).mpr hsum_enn

lemma summable_norm_comp {ι : Type*} (η : ι → Measure X)
    [∀ i, (η i).Regular] [∀ i, IsFiniteMeasure (η i)]
    (hpair : Pairwise fun i j => η i ⟂ₘ η j)
    (Λ : C(X, ℂ) →L[ℂ] ℂ) :
    Summable fun i => ‖comp (η i) Λ‖ :=
  summable_of_sum_le (fun _ => norm_nonneg _) (sum_norm_comp_le η hpair Λ)

lemma tsum_norm_comp_le {ι : Type*} (η : ι → Measure X)
    [∀ i, (η i).Regular] [∀ i, IsFiniteMeasure (η i)]
    (hpair : Pairwise fun i j => η i ⟂ₘ η j)
    (Λ : C(X, ℂ) →L[ℂ] ℂ) :
    ∑' i, ‖comp (η i) Λ‖ ≤ ‖Λ‖ :=
  (summable_norm_comp η hpair Λ).tsum_le_of_sum_le (sum_norm_comp_le η hpair Λ)

lemma summable_ofDensity_comp {ι : Type*} (η : ι → Measure X)
    [∀ i, (η i).Regular] [∀ i, IsFiniteMeasure (η i)]
    (hpair : Pairwise fun i j => η i ⟂ₘ η j)
    (Λ : C(X, ℂ) →L[ℂ] ℂ) :
    Summable fun i => ofDensity (η i) (comp (η i) Λ) := by
  refine Summable.of_norm ?_
  have heq : (fun i => ‖ofDensity (η i) (comp (η i) Λ)‖) = fun i => ‖comp (η i) Λ‖ :=
    funext fun i => norm_ofDensity _
  rw [heq]
  exact summable_norm_comp η hpair Λ

lemma comp_tsum_ofDensity_comp {ι : Type*} (η : ι → Measure X)
    [∀ i, (η i).Regular] [∀ i, IsFiniteMeasure (η i)]
    (hpair : Pairwise fun i j => η i ⟂ₘ η j)
    (Λ : C(X, ℂ) →L[ℂ] ℂ) (j : ι) :
    comp (η j) (∑' i, ofDensity (η i) (comp (η i) Λ)) = comp (η j) Λ := by
  classical
  have hsum := summable_ofDensity_comp η hpair Λ
  rw [(comp (η j)).map_tsum hsum]
  rw [tsum_eq_single j]
  · exact comp_ofDensity_self (η j) (comp (η j) Λ)
  · intro i hij
    exact comp_ofDensity_of_mutuallySingular (comp (η i) Λ) (hpair hij)

lemma tsum_ofDensity_comp_eq_of_maximal {ι : Type*} (η : ι → Measure X)
    [∀ i, (η i).Regular] [∀ i, IsFiniteMeasure (η i)]
    (hpair : Pairwise fun i j => η i ⟂ₘ η j)
    (hmax : ∀ (ρ : Measure X), ρ.Regular → IsFiniteMeasure ρ →
      (∀ i, ρ ⟂ₘ η i) → ρ = 0)
    (Λ : C(X, ℂ) →L[ℂ] ℂ) :
    ∑' i, ofDensity (η i) (comp (η i) Λ) = Λ := by
  let R : C(X, ℂ) →L[ℂ] ℂ := Λ - ∑' i, ofDensity (η i) (comp (η i) Λ)
  have hR_sing : ∀ j, tvMeasure R ⟂ₘ η j := fun j => by
    rw [← comp_eq_zero_iff_mutuallySingular]
    dsimp only [R]
    rw [map_sub, comp_tsum_ofDensity_comp η hpair Λ j, sub_self]
  have hR_tv0 : tvMeasure R = 0 := hmax (tvMeasure R) inferInstance inferInstance hR_sing
  have hR0 : R = 0 := (norm_eq_zero (a := R)).mp (by rw [← tvMeasure_univ_toReal R, hR_tv0]; simp)
  exact (sub_eq_zero.mp hR0).symm

end OfDensityAndComp

section IndicatorL1

variable {Y : Type*} [MeasurableSpace Y]

lemma coeFn_finset_sum_L1 {ι : Type*} {ρ : Measure Y} (s : Finset ι) (f : ι → Lp ℂ 1 ρ) :
    ((∑ i ∈ s, f i : Lp ℂ 1 ρ) : Y → ℂ) =ᵐ[ρ] fun y => ∑ i ∈ s, (f i : Y → ℂ) y := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℂ 1 ρ] with y hy
    simpa using hy
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with y h1 h2
    rw [h1, Pi.add_apply, h2, Finset.sum_insert ha]

noncomputable def indicatorLpFun {ρ : Measure Y} {T : Set Y} (hT : MeasurableSet T)
    (u : Lp ℂ 1 ρ) : Lp ℂ 1 ρ :=
  (memLp_one_iff_integrable.mpr ((L1.integrable_coeFn u).indicator hT)).toLp
    (T.indicator (u : Y → ℂ))

lemma coeFn_indicatorLpFun {ρ : Measure Y} {T : Set Y} (hT : MeasurableSet T) (u : Lp ℂ 1 ρ) :
    (indicatorLpFun hT u : Y → ℂ) =ᵐ[ρ] T.indicator (u : Y → ℂ) :=
  MemLp.coeFn_toLp _

lemma norm_indicatorLpFun_eq {ρ : Measure Y} {T : Set Y} (hT : MeasurableSet T) (u : Lp ℂ 1 ρ) :
    ‖indicatorLpFun hT u‖ = ∫ y in T, ‖(u : Y → ℂ) y‖ ∂ρ := by
  rw [L1.norm_eq_integral_norm, ← integral_indicator hT]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_indicatorLpFun hT u] with y hy
  rw [hy]
  by_cases hyT : y ∈ T <;> simp [hyT]

lemma norm_indicatorLpFun_le {ρ : Measure Y} {T : Set Y} (hT : MeasurableSet T) (u : Lp ℂ 1 ρ) :
    ‖indicatorLpFun hT u‖ ≤ ‖u‖ := by
  rw [norm_indicatorLpFun_eq hT u, L1.norm_eq_integral_norm u]
  exact setIntegral_le_integral (L1.integrable_coeFn u).norm
    (Filter.Eventually.of_forall fun _ => norm_nonneg _)

noncomputable def indicatorLp {ρ : Measure Y} {T : Set Y} (hT : MeasurableSet T) :
    Lp ℂ 1 ρ →L[ℂ] Lp ℂ 1 ρ :=
  LinearMap.mkContinuous
    { toFun := indicatorLpFun hT
      map_add' := fun u₁ u₂ => by
        apply Lp.ext_iff.mpr
        filter_upwards [coeFn_indicatorLpFun hT (u₁ + u₂),
          Lp.coeFn_add (indicatorLpFun hT u₁) (indicatorLpFun hT u₂),
          Lp.coeFn_add u₁ u₂, coeFn_indicatorLpFun hT u₁, coeFn_indicatorLpFun hT u₂]
          with y h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h4, h5]
        by_cases hyT : y ∈ T
        · rw [Set.indicator_of_mem hyT, Set.indicator_of_mem hyT, Set.indicator_of_mem hyT,
            h3, Pi.add_apply]
        · rw [Set.indicator_of_notMem hyT, Set.indicator_of_notMem hyT,
            Set.indicator_of_notMem hyT, add_zero]
      map_smul' := fun c u => by
        apply Lp.ext_iff.mpr
        simp only [RingHom.id_apply]
        filter_upwards [coeFn_indicatorLpFun hT (c • u),
          Lp.coeFn_smul c (indicatorLpFun hT u),
          Lp.coeFn_smul c u, coeFn_indicatorLpFun hT u] with y h1 h2 h3 h4
        rw [h1, h2, Pi.smul_apply, h4]
        by_cases hyT : y ∈ T
        · rw [Set.indicator_of_mem hyT, Set.indicator_of_mem hyT, h3, Pi.smul_apply]
        · rw [Set.indicator_of_notMem hyT, Set.indicator_of_notMem hyT, smul_zero] }
    1 fun u => by rw [one_mul]; exact norm_indicatorLpFun_le hT u

lemma coeFn_indicatorLp {ρ : Measure Y} {T : Set Y} (hT : MeasurableSet T) (u : Lp ℂ 1 ρ) :
    (indicatorLp hT u : Y → ℂ) =ᵐ[ρ] T.indicator (u : Y → ℂ) :=
  coeFn_indicatorLpFun hT u

lemma norm_indicatorLp_eq {ρ : Measure Y} {T : Set Y} (hT : MeasurableSet T) (u : Lp ℂ 1 ρ) :
    ‖indicatorLp hT u‖ = ∫ y in T, ‖(u : Y → ℂ) y‖ ∂ρ :=
  norm_indicatorLpFun_eq hT u

lemma norm_indicatorLp_le {ρ : Measure Y} {T : Set Y} (hT : MeasurableSet T) (u : Lp ℂ 1 ρ) :
    ‖indicatorLp hT u‖ ≤ ‖u‖ :=
  norm_indicatorLpFun_le hT u

lemma indicatorLp_indicatorLp_self {ρ : Measure Y} {T : Set Y} (hT : MeasurableSet T)
    (u : Lp ℂ 1 ρ) :
    indicatorLp hT (indicatorLp hT u) = indicatorLp hT u := by
  apply Lp.ext_iff.mpr
  filter_upwards [coeFn_indicatorLp hT (indicatorLp hT u), coeFn_indicatorLp hT u] with y h1 h2
  rw [h1]
  by_cases hyT : y ∈ T
  · rw [Set.indicator_of_mem hyT]
  · rw [Set.indicator_of_notMem hyT, h2, Set.indicator_of_notMem hyT]

lemma indicatorLp_indicatorLp_of_disjoint {ρ : Measure Y} {T₁ T₂ : Set Y}
    (hT₁ : MeasurableSet T₁) (hT₂ : MeasurableSet T₂) (hdisj : Disjoint T₁ T₂) (u : Lp ℂ 1 ρ) :
    indicatorLp hT₁ (indicatorLp hT₂ u) = 0 := by
  apply Lp.ext_iff.mpr
  filter_upwards [coeFn_indicatorLp hT₁ (indicatorLp hT₂ u), coeFn_indicatorLp hT₂ u,
    Lp.coeFn_zero ℂ 1 ρ] with y h1 h2 h0
  rw [h1, h0, Pi.zero_apply]
  by_cases hy₁ : y ∈ T₁
  · have hy₂ : y ∉ T₂ := Set.disjoint_left.mp hdisj hy₁
    rw [Set.indicator_of_mem hy₁, h2, Set.indicator_of_notMem hy₂]
  · rw [Set.indicator_of_notMem hy₁]

lemma indicatorLp_smulLp [TopologicalSpace Y] [CompactSpace Y] [BorelSpace Y]
    {ρ : Measure Y} {T : Set Y} (hT : MeasurableSet T) (f : C(Y, ℂ)) (u : Lp ℂ 1 ρ) :
    indicatorLp hT (smulLp f u) = smulLp f (indicatorLp hT u) := by
  apply Lp.ext_iff.mpr
  filter_upwards [coeFn_indicatorLp hT (smulLp f u), coeFn_smulLp f (indicatorLp hT u),
    coeFn_smulLp f u, coeFn_indicatorLp hT u] with y h1 h2 h3 h4
  rw [h1, h2, h4]
  by_cases hyT : y ∈ T
  · simp [hyT, h3]
  · simp [hyT]

lemma sum_indicatorLp_fin {m : ℕ} {ρ : Measure Y} {T : Fin m → Set Y}
    (hTm : ∀ j, MeasurableSet (T j)) (hTd : Pairwise fun i j => Disjoint (T i) (T j))
    (u : Lp ℂ 1 ρ) :
    ∑ j : Fin m, indicatorLp (hTm j) u = indicatorLp (MeasurableSet.iUnion hTm) u := by
  apply Lp.ext_iff.mpr
  have hall : ∀ᵐ y ∂ρ, ∀ j : Fin m, (indicatorLp (hTm j) u : Y → ℂ) y = (T j).indicator (u : Y → ℂ) y :=
    ae_all_iff.mpr fun j => coeFn_indicatorLp (hTm j) u
  filter_upwards [coeFn_finset_sum_L1 Finset.univ (fun j => indicatorLp (hTm j) u),
    coeFn_indicatorLp (MeasurableSet.iUnion hTm) u, hall] with y h1 h2 h3
  rw [h1, h2]
  simp_rw [h3]
  by_cases hy : y ∈ ⋃ j : Fin m, T j
  · rw [Set.indicator_of_mem hy]
    obtain ⟨j₀, hj₀⟩ := Set.mem_iUnion.mp hy
    rw [Finset.sum_eq_single j₀]
    · exact Set.indicator_of_mem hj₀ _
    · intro j _ hjne
      exact Set.indicator_of_notMem (Set.disjoint_left.mp (hTd hjne.symm) hj₀) _
    · intro h; exact False.elim (h (Finset.mem_univ j₀))
  · rw [Set.indicator_of_notMem hy]
    refine Finset.sum_eq_zero fun j _ => ?_
    exact Set.indicator_of_notMem (fun hj => hy (Set.mem_iUnion.mpr ⟨j, hj⟩)) _

lemma indicatorLp_eq_self_of_ae_support {ρ : Measure Y} {T : Set Y} (hT : MeasurableSet T)
    {u : Lp ℂ 1 ρ} (hsupp : ∀ᵐ y ∂ρ, y ∉ T → (u : Y → ℂ) y = 0) :
    indicatorLp hT u = u := by
  apply Lp.ext_iff.mpr
  filter_upwards [coeFn_indicatorLp hT u, hsupp] with y h1 h2
  rw [h1]
  by_cases hyT : y ∈ T
  · rw [Set.indicator_of_mem hyT]
  · rw [Set.indicator_of_notMem hyT, h2 hyT]

end IndicatorL1

section DualRetraction

variable {K Y : Type*}
  [TopologicalSpace K] [CompactSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K]
  [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]

/-- Support set `{y | 0 < (η.map π).rnDeriv ν y}` of pushforward measure w.r.t. `ν`. -/
def pushSupp (π : C(K, Y)) (η : Measure K) (ν : Measure Y) : Set Y :=
  { y : Y | 0 < (η.map π).rnDeriv ν y }

omit [CompactSpace K] [T2Space K] [BorelSpace K] [CompactSpace Y] [T2Space Y] [BorelSpace Y] in
lemma measurableSet_pushSupp (π : C(K, Y)) (η : Measure K) (ν : Measure Y) :
    MeasurableSet (pushSupp π η ν) :=
  measurableSet_lt measurable_const (Measure.measurable_rnDeriv _ _)

omit [CompactSpace K] [T2Space K] [CompactSpace Y] [T2Space Y] in
lemma measure_pushSupp_pos_of_ne_zero {π : C(K, Y)} {η : Measure K} {ν : Measure Y}
    [IsFiniteMeasure η] [IsFiniteMeasure ν] (hη0 : η ≠ 0) (hac : η.map π ≪ ν) :
    0 < ν (pushSupp π η ν) := by
  by_contra h0
  push Not at h0
  have hν0 : ν (pushSupp π η ν) = 0 := le_antisymm h0 zero_le
  have hae0 : (η.map π).rnDeriv ν =ᵐ[ν] 0 := by
    rw [Filter.EventuallyEq, MeasureTheory.ae_iff]
    refine measure_mono_null (fun y hy => ?_) hν0
    exact pos_iff_ne_zero.mpr hy
  have hmap_univ : (η.map π) Set.univ = 0 := by
    rw [← Measure.lintegral_rnDeriv hac, lintegral_congr_ae hae0]
    simp
  rw [Measure.map_apply π.continuous.measurable MeasurableSet.univ, Set.preimage_univ,
    Measure.measure_univ_eq_zero] at hmap_univ
  exact hη0 hmap_univ

omit [CompactSpace K] [CompactSpace Y] in
/-- Overlap bound: at most `N` pairwise mutually singular regular measures on `K` can have
overlapping pushforward supports over `Y` when every fiber of `π` has cardinality `≤ N`. -/
lemma overlap_le_N {π : C(K, Y)} {N : ℕ}
    (hfib : ∀ (y : Y) (x : Fin (N + 1) → K), Function.Injective x → (∀ i, π (x i) = y) → False)
    {ν : Measure Y} [IsFiniteMeasure ν]
    (η : Fin (N + 1) → Measure K) [∀ i, (η i).Regular] [∀ i, IsFiniteMeasure (η i)]
    (hpair : Pairwise fun i j => η i ⟂ₘ η j)
    (hac : ∀ i, (η i).map π ≪ ν) :
    ν (⋂ i : Fin (N + 1), pushSupp π (η i) ν) = 0 := by
  obtain ⟨B, hBm, hBd, hB0⟩ :=
    exists_pairwiseDisjoint_of_pairwise_mutuallySingular η hpair Finset.univ
  have hC_ex : ∀ (i : Fin (N + 1)) (n : ℕ), ∃ C : Set K, C ⊆ B i ∧ IsCompact C ∧
      η i (B i \ C) < (1 : ℝ≥0∞) / (n + 1 : ℕ) := by
    intro i n
    have hpos : (1 : ℝ≥0∞) / (n + 1 : ℕ) ≠ 0 := by
      rw [one_div, ENNReal.inv_ne_zero]; exact ENNReal.natCast_ne_top _
    exact (hBm i).exists_isCompact_sdiff_lt (measure_ne_top (η i) (B i)) hpos
  choose C hCB hCc hCμ using hC_ex
  let D : Fin (N + 1) → Set K := fun i => ⋃ n : ℕ, C i n
  have hDB : ∀ i, D i ⊆ B i := fun i => Set.iUnion_subset fun n => hCB i n
  have hDd : Pairwise fun i j => Disjoint (D i) (D j) := fun i j hij =>
    (hBd i (Finset.mem_univ i) j (Finset.mem_univ j) hij).mono (hDB i) (hDB j)
  have hD_compl : ∀ i, η i (D i)ᶜ = 0 := fun i => by
    have hdiff0 : η i (B i \ D i) = 0 := by
      refine le_antisymm ?_ zero_le
      have hle : ∀ n : ℕ, η i (B i \ D i) ≤ (1 : ℝ≥0∞) / (n + 1 : ℕ) := fun n =>
        (measure_mono (Set.sdiff_subset_sdiff_right (Set.subset_iUnion (C i) n))).trans (hCμ i n).le
      have htend : Filter.Tendsto (fun n : ℕ => (1 : ℝ≥0∞) / (n + 1 : ℕ)) Filter.atTop (nhds 0) := by
        have h1 : Filter.Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) Filter.atTop (nhds 0) :=
          ENNReal.tendsto_inv_nat_nhds_zero.comp (Filter.tendsto_add_atTop_nat 1)
        simpa [one_div] using h1
      exact ge_of_tendsto' htend hle
    have hsub : (D i)ᶜ ⊆ (B i)ᶜ ∪ (B i \ D i) := fun x hx => by
      by_cases hxB : x ∈ B i
      · exact Or.inr ⟨hxB, hx⟩
      · exact Or.inl hxB
    exact measure_mono_null hsub (measure_union_null (hB0 i (Finset.mem_univ i)) hdiff0)
  let E : Fin (N + 1) → Set Y := fun i => π '' D i
  have hEm : ∀ i, MeasurableSet (E i) := fun i => by
    have heq : E i = ⋃ n : ℕ, π '' C i n := Set.image_iUnion
    rw [heq]
    exact MeasurableSet.iUnion fun n => ((hCc i n).image π.continuous).isClosed.measurableSet
  have hE_empty : ⋂ i : Fin (N + 1), E i = ∅ := by
    ext y
    simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall]
    by_contra hall
    push Not at hall
    choose x hxD hxπ using hall
    have hx_inj : Function.Injective x := fun i j hij => by
      by_contra hne
      exact Set.disjoint_left.mp (hDd hne) (hxD i) (hij ▸ hxD j)
    exact hfib y x hx_inj hxπ
  have hSdiff0 : ∀ i, ν (pushSupp π (η i) ν \ E i) = 0 := fun i => by
    have hmap_Ec : ((η i).map π) (E i)ᶜ = 0 := by
      rw [Measure.map_apply π.continuous.measurable (hEm i).compl]
      refine measure_mono_null (fun x hx hxD => hx ⟨x, hxD, rfl⟩) (hD_compl i)
    have hlint0 : ∫⁻ y in pushSupp π (η i) ν \ E i, ((η i).map π).rnDeriv ν y ∂ν = 0 := by
      refine le_antisymm ?_ zero_le
      calc ∫⁻ y in pushSupp π (η i) ν \ E i, ((η i).map π).rnDeriv ν y ∂ν
          ≤ ∫⁻ y in (E i)ᶜ, ((η i).map π).rnDeriv ν y ∂ν :=
            lintegral_mono_set (fun y hy => hy.2)
        _ = ((η i).map π) (E i)ᶜ := Measure.setLIntegral_rnDeriv' (hac i) (hEm i).compl
        _ = 0 := hmap_Ec
    have hae0 : ∀ᵐ y ∂(ν.restrict (pushSupp π (η i) ν \ E i)),
        ((η i).map π).rnDeriv ν y = 0 :=
      (lintegral_eq_zero_iff (Measure.measurable_rnDeriv _ _)).mp hlint0
    have hmem : ∀ᵐ y ∂(ν.restrict (pushSupp π (η i) ν \ E i)),
        y ∈ pushSupp π (η i) ν \ E i :=
      ae_restrict_mem ((measurableSet_pushSupp π (η i) ν).diff (hEm i))
    have hfalse : ∀ᵐ y ∂(ν.restrict (pushSupp π (η i) ν \ E i)), False := by
      filter_upwards [hae0, hmem] with y h1 h2
      have hpos : 0 < ((η i).map π).rnDeriv ν y := h2.1
      rw [h1] at hpos
      exact lt_irrefl _ hpos
    rw [MeasureTheory.ae_iff] at hfalse
    simpa [Measure.restrict_apply_univ] using hfalse
  have hcov : (⋂ i : Fin (N + 1), pushSupp π (η i) ν) ⊆
      ⋃ i : Fin (N + 1), pushSupp π (η i) ν \ E i := fun y hy => by
    have hnotall : ¬ ∀ i, y ∈ E i := fun hall => by
      have : y ∈ ⋂ i, E i := Set.mem_iInter.mpr hall
      rw [hE_empty] at this
      exact this
    push Not at hnotall
    obtain ⟨i, hi⟩ := hnotall
    exact Set.mem_iUnion.mpr ⟨i, Set.mem_iInter.mp hy i, hi⟩
  exact measure_mono_null hcov (measure_iUnion_null hSdiff0)

/-- A measure `η` on `K` is `π`-univalent if every Borel subset of `K` agrees `η`-a.e. with
a `π`-pullback of a Borel subset of `Y`. -/
def IsPiUnivalent (π : C(K, Y)) (η : Measure K) : Prop :=
  ∀ E : Set K, MeasurableSet E → ∃ A : Set Y, MeasurableSet A ∧ η (symmDiff E (π ⁻¹' A)) = 0

omit [CompactSpace K] [CompactSpace Y] in
lemma exists_piUnivalent_le {π : C(K, Y)} {N : ℕ}
    (hfib : ∀ (y : Y) (x : Fin (N + 1) → K), Function.Injective x → (∀ i, π (x i) = y) → False)
    {ν : Measure Y} [IsFiniteMeasure ν]
    {η : Measure K} [η.Regular] [IsFiniteMeasure η]
    (hη0 : η ≠ 0) (hac : η.map π ≪ ν) :
    ∃ θ : Measure K, θ.Regular ∧ IsProbabilityMeasure θ ∧ θ ≪ η ∧ θ.map π ≪ ν ∧
      IsPiUnivalent π θ := by
  let P : ℕ → Prop := fun k =>
    ∃ σ : Fin k → Measure K,
      (∀ i, (σ i).Regular ∧ IsFiniteMeasure (σ i) ∧ σ i ≤ η) ∧
      (Pairwise fun i j => σ i ⟂ₘ σ j) ∧
      0 < ν (⋂ i : Fin k, pushSupp π (σ i) ν)
  have hP1 : P 1 := by
    refine ⟨fun _ => η, fun _ => ⟨inferInstance, inferInstance, le_rfl⟩,
      fun i j hij => False.elim (hij (Subsingleton.elim i j)), ?_⟩
    have heq : (⋂ _ : Fin 1, pushSupp π η ν) = pushSupp π η ν := by ext y; simp
    rw [heq]
    exact measure_pushSupp_pos_of_ne_zero hη0 hac
  have hnotPN : ¬ P (N + 1) := by
    rintro ⟨σ, hσ, hpair, hpos⟩
    have : ∀ i, (σ i).Regular := fun i => (hσ i).1
    have : ∀ i, IsFiniteMeasure (σ i) := fun i => (hσ i).2.1
    have hσ_ac : ∀ i, (σ i).map π ≪ ν := fun i =>
      ((hσ i).2.2.absolutelyContinuous.map π.continuous.measurable).trans hac
    have h0 := overlap_le_N hfib σ hpair hσ_ac
    rw [h0] at hpos
    exact lt_irrefl _ hpos
  classical
  have hex_not : ∃ m : ℕ, ¬ P (m + 1) := ⟨N, hnotPN⟩
  let m : ℕ := Nat.find hex_not
  have hnot_succ : ¬ P (m + 1) := Nat.find_spec hex_not
  have hm_pos : 0 < m := by
    by_contra hm0
    have h0 : m = 0 := Nat.eq_zero_of_not_pos hm0
    rw [h0] at hnot_succ
    exact hnot_succ hP1
  have hPm : P m := by
    have hlt : m - 1 < m := Nat.sub_lt hm_pos zero_lt_one
    have hnn : ¬ ¬ P (m - 1 + 1) := Nat.find_min hex_not hlt
    rw [Nat.sub_add_cancel hm_pos] at hnn
    exact not_not.mp hnn
  rcases hPm with ⟨σ, hσ, hpair, hposA⟩
  have : ∀ i, (σ i).Regular := fun i => (hσ i).1
  have : ∀ i, IsFiniteMeasure (σ i) := fun i => (hσ i).2.1
  have hσ_ac : ∀ i, (σ i).map π ≪ ν := fun i =>
    ((hσ i).2.2.absolutelyContinuous.map π.continuous.measurable).trans hac
  let A₀ : Set Y := ⋂ i : Fin m, pushSupp π (σ i) ν
  have hA₀m : MeasurableSet A₀ := MeasurableSet.iInter fun i => measurableSet_pushSupp π (σ i) ν
  let i₀ : Fin m := ⟨0, hm_pos⟩
  let τ : Measure K := (σ i₀).restrict (π ⁻¹' A₀)
  have hτ_le : τ ≤ σ i₀ := Measure.restrict_le_self
  have hτ_le_η : τ ≤ η := hτ_le.trans (hσ i₀).2.2
  have hτ_reg : τ.Regular := Measure.Regular.restrict_of_measure_ne_top (measure_ne_top _ _)
  have hτ_fin : IsFiniteMeasure τ := isFiniteMeasure_of_le (σ i₀) hτ_le
  have hτ_ac : τ.map π ≪ ν := (hτ_le.absolutelyContinuous.map π.continuous.measurable).trans (hσ_ac i₀)
  have hτ_pos : 0 < τ Set.univ := by
    have h1 : τ Set.univ = ((σ i₀).map π) A₀ := by
      rw [Measure.restrict_apply_univ, Measure.map_apply π.continuous.measurable hA₀m]
    rw [h1, ← Measure.setLIntegral_rnDeriv' (hσ_ac i₀) hA₀m]
    by_contra h0
    push Not at h0
    have hlint0 : ∫⁻ y in A₀, ((σ i₀).map π).rnDeriv ν y ∂ν = 0 := le_antisymm h0 zero_le
    have hae0 := (lintegral_eq_zero_iff (Measure.measurable_rnDeriv _ _)).mp hlint0
    have hmem : ∀ᵐ y ∂(ν.restrict A₀), y ∈ A₀ := ae_restrict_mem hA₀m
    have hfalse : ∀ᵐ y ∂(ν.restrict A₀), False := by
      filter_upwards [hae0, hmem] with y h1y h2y
      have hpy : 0 < ((σ i₀).map π).rnDeriv ν y := Set.mem_iInter.mp h2y i₀
      rw [h1y] at hpy; exact lt_irrefl _ hpy
    rw [MeasureTheory.ae_iff] at hfalse
    simp only [not_false_eq_true, Set.ofPred_true, Measure.restrict_apply_univ] at hfalse
    rw [hfalse] at hposA
    exact lt_irrefl _ hposA
  have hτ_univ : IsPiUnivalent π τ := by
    intro E hEm
    let τ₁ : Measure K := τ.restrict E
    let τ₂ : Measure K := τ.restrict Eᶜ
    have hτ₁_le : τ₁ ≤ τ := Measure.restrict_le_self
    have hτ₂_le : τ₂ ≤ τ := Measure.restrict_le_self
    have hτ₁_reg : τ₁.Regular := Measure.Regular.restrict_of_measure_ne_top (measure_ne_top _ _)
    have hτ₂_reg : τ₂.Regular := Measure.Regular.restrict_of_measure_ne_top (measure_ne_top _ _)
    have hτ₁_fin : IsFiniteMeasure τ₁ := isFiniteMeasure_of_le τ hτ₁_le
    have hτ₂_fin : IsFiniteMeasure τ₂ := isFiniteMeasure_of_le τ hτ₂_le
    have hτ₁_ac : τ₁.map π ≪ ν := (hτ₁_le.absolutelyContinuous.map π.continuous.measurable).trans hτ_ac
    have hτ₂_ac : τ₂.map π ≪ ν := (hτ₂_le.absolutelyContinuous.map π.continuous.measurable).trans hτ_ac
    have hτ₁₂_ms : τ₁ ⟂ₘ τ₂ := by
      refine ⟨Eᶜ, hEm.compl, ?_, ?_⟩
      · rw [Measure.restrict_apply hEm.compl, Set.compl_inter_self, measure_empty]
      · rw [compl_compl, Measure.restrict_apply hEm, Set.inter_compl_self, measure_empty]
    let σ' : Fin (m + 1) → Measure K := fun j =>
      if h : j.val < m then
        if (⟨j.val, h⟩ : Fin m) = i₀ then τ₁ else σ ⟨j.val, h⟩
      else τ₂
    have hσ'_prop : ∀ j, (σ' j).Regular ∧ IsFiniteMeasure (σ' j) ∧ σ' j ≤ η := fun j => by
      dsimp only [σ']
      split_ifs with h1 h2
      · exact ⟨hτ₁_reg, hτ₁_fin, hτ₁_le.trans hτ_le_η⟩
      · exact hσ ⟨j.val, h1⟩
      · exact ⟨hτ₂_reg, hτ₂_fin, hτ₂_le.trans hτ_le_η⟩
    have hσ'_pair : Pairwise fun j₁ j₂ => σ' j₁ ⟂ₘ σ' j₂ := by
      intro j₁ j₂ hne
      dsimp only [σ']
      by_cases h1 : j₁.val < m <;> by_cases h2 : j₂.val < m
      · rw [dif_pos h1, dif_pos h2]
        by_cases h10 : (⟨j₁.val, h1⟩ : Fin m) = i₀ <;> by_cases h20 : (⟨j₂.val, h2⟩ : Fin m) = i₀
        · exact False.elim (hne (Fin.ext (congrArg (Fin.val : Fin m → ℕ) (h10.trans h20.symm))))
        · rw [if_pos h10, if_neg h20]
          exact (hpair (show i₀ ≠ ⟨j₂.val, h2⟩ from Ne.symm h20)).mono (hτ₁_le.trans hτ_le) le_rfl
        · rw [if_neg h10, if_pos h20]
          exact (hpair (show ⟨j₁.val, h1⟩ ≠ i₀ from h10)).mono le_rfl (hτ₁_le.trans hτ_le)
        · rw [if_neg h10, if_neg h20]
          exact hpair (fun heq => hne (Fin.ext (congrArg (Fin.val : Fin m → ℕ) heq)))
      · rw [dif_pos h1, dif_neg h2]
        by_cases h10 : (⟨j₁.val, h1⟩ : Fin m) = i₀
        · rw [if_pos h10]; exact hτ₁₂_ms
        · rw [if_neg h10]
          exact (hpair (show ⟨j₁.val, h1⟩ ≠ i₀ from h10)).mono le_rfl (hτ₂_le.trans hτ_le)
      · rw [dif_neg h1, dif_pos h2]
        by_cases h20 : (⟨j₂.val, h2⟩ : Fin m) = i₀
        · rw [if_pos h20]; exact hτ₁₂_ms.symm
        · rw [if_neg h20]
          exact (hpair (show i₀ ≠ ⟨j₂.val, h2⟩ from Ne.symm h20)).mono (hτ₂_le.trans hτ_le) le_rfl
      · have hj1 : j₁.val = m := by omega
        have hj2 : j₂.val = m := by omega
        exact False.elim (hne (Fin.ext (hj1.trans hj2.symm)))
    have hinter0 : ν (⋂ j : Fin (m + 1), pushSupp π (σ' j) ν) = 0 := by
      by_contra hne0
      exact hnot_succ ⟨σ', hσ'_prop, hσ'_pair, pos_iff_ne_zero.mpr hne0⟩
    let S₁ : Set Y := pushSupp π τ₁ ν
    let S₂ : Set Y := pushSupp π τ₂ ν
    have hS₁m : MeasurableSet S₁ := measurableSet_pushSupp π τ₁ ν
    have hS₂m : MeasurableSet S₂ := measurableSet_pushSupp π τ₂ ν
    have hA₀S₁S₂ : A₀ ∩ S₁ ∩ S₂ ⊆ ⋂ j : Fin (m + 1), pushSupp π (σ' j) ν := by
      intro y ⟨⟨hyA, hy1⟩, hy2⟩
      refine Set.mem_iInter.mpr fun j => ?_
      dsimp only [σ']
      split_ifs with h1 h10
      · exact hy1
      · exact Set.mem_iInter.mp hyA ⟨j.val, h1⟩
      · exact hy2
    have hν_A₀S₁S₂ : ν (A₀ ∩ S₁ ∩ S₂) = 0 := measure_mono_null hA₀S₁S₂ hinter0
    have hS₁_sub_A₀ : ν (S₁ \ A₀) = 0 := by
      have hmap_Ac : (τ₁.map π) A₀ᶜ = 0 := by
        rw [Measure.map_apply π.continuous.measurable hA₀m.compl]
        have hle : τ₁ (π ⁻¹' A₀ᶜ) ≤ τ (π ⁻¹' A₀ᶜ) := hτ₁_le _
        have hτ0 : τ (π ⁻¹' A₀ᶜ) = 0 := by
          dsimp only [τ]
          rw [Measure.restrict_apply (π.continuous.measurable hA₀m.compl),
            Set.preimage_compl, Set.compl_inter_self, measure_empty]
        exact le_antisymm (hle.trans hτ0.le) zero_le
      have hlint0 : ∫⁻ y in S₁ \ A₀, (τ₁.map π).rnDeriv ν y ∂ν = 0 := by
        refine le_antisymm ?_ zero_le
        calc ∫⁻ y in S₁ \ A₀, (τ₁.map π).rnDeriv ν y ∂ν
            ≤ ∫⁻ y in A₀ᶜ, (τ₁.map π).rnDeriv ν y ∂ν := lintegral_mono_set (fun y hy => hy.2)
          _ = (τ₁.map π) A₀ᶜ := Measure.setLIntegral_rnDeriv' hτ₁_ac hA₀m.compl
          _ = 0 := hmap_Ac
      have hae0 := (lintegral_eq_zero_iff (Measure.measurable_rnDeriv _ _)).mp hlint0
      have hmem : ∀ᵐ y ∂(ν.restrict (S₁ \ A₀)), y ∈ S₁ \ A₀ := ae_restrict_mem (hS₁m.diff hA₀m)
      have hfalse : ∀ᵐ y ∂(ν.restrict (S₁ \ A₀)), False := by
        filter_upwards [hae0, hmem] with y h1 h2
        have hpy : 0 < (τ₁.map π).rnDeriv ν y := h2.1
        rw [h1] at hpy; exact lt_irrefl _ hpy
      rw [MeasureTheory.ae_iff] at hfalse
      simpa [Measure.restrict_apply_univ] using hfalse
    have hν_S₁S₂ : ν (S₁ ∩ S₂) = 0 := by
      have hcov : S₁ ∩ S₂ ⊆ (A₀ ∩ S₁ ∩ S₂) ∪ (S₁ \ A₀) := fun y ⟨hy1, hy2⟩ => by
        by_cases hyA : y ∈ A₀
        · exact Or.inl ⟨⟨hyA, hy1⟩, hy2⟩
        · exact Or.inr ⟨hy1, hyA⟩
      exact measure_mono_null hcov (measure_union_null hν_A₀S₁S₂ hS₁_sub_A₀)
    refine ⟨S₁, hS₁m, ?_⟩
    have h1 : τ (E \ π ⁻¹' S₁) = 0 := by
      have heq : τ (E \ π ⁻¹' S₁) = (τ₁.map π) S₁ᶜ := by
        rw [Measure.map_apply π.continuous.measurable hS₁m.compl]
        dsimp only [τ₁]
        rw [Measure.restrict_apply (π.continuous.measurable hS₁m.compl), Set.preimage_compl]
        congr 1; ext x; simp [Set.sdiff_eq, and_comm]
      rw [heq, ← Measure.setLIntegral_rnDeriv' hτ₁_ac hS₁m.compl]
      refine (lintegral_eq_zero_iff (Measure.measurable_rnDeriv _ _)).mpr ?_
      filter_upwards [ae_restrict_mem hS₁m.compl] with y hy
      by_contra hne
      exact hy (pos_iff_ne_zero.mpr hne)
    have h2 : τ (π ⁻¹' S₁ \ E) = 0 := by
      have heq : τ (π ⁻¹' S₁ \ E) = (τ₂.map π) S₁ := by
        rw [Measure.map_apply π.continuous.measurable hS₁m]
        dsimp only [τ₂]
        rw [Measure.restrict_apply (π.continuous.measurable hS₁m)]
        congr 1
      rw [heq, ← Measure.setLIntegral_rnDeriv' hτ₂_ac hS₁m]
      refine (lintegral_eq_zero_iff (Measure.measurable_rnDeriv _ _)).mpr ?_
      have hnotS₂ : ∀ᵐ y ∂(ν.restrict S₁), y ∉ S₂ := by
        rw [MeasureTheory.ae_iff]
        have heq_set : {y | ¬ y ∉ S₂} = S₂ := by ext y; simp
        rw [heq_set, Measure.restrict_apply hS₂m, Set.inter_comm]
        exact hν_S₁S₂
      filter_upwards [hnotS₂] with y hy
      by_contra hne
      exact hy (pos_iff_ne_zero.mpr hne)
    rw [symmDiff_def]
    exact measure_union_null h1 h2
  let c : ℝ≥0∞ := (τ Set.univ)⁻¹
  have hc_ne_top : c ≠ ⊤ := ENNReal.inv_ne_top.mpr hτ_pos.ne'
  let θ : Measure K := c • τ
  have hθ_reg : θ.Regular := Measure.Regular.smul hc_ne_top
  have hθ_prob : IsProbabilityMeasure θ :=
    ⟨by simp [θ, c, ENNReal.inv_mul_cancel hτ_pos.ne' (measure_ne_top τ Set.univ)]⟩
  have hθ_ac_η : θ ≪ η := (Measure.AbsolutelyContinuous.rfl.smul_left c).trans hτ_le_η.absolutelyContinuous
  have hθ_ac_ν : θ.map π ≪ ν := (hθ_ac_η.map π.continuous.measurable).trans hac
  have hθ_univ : IsPiUnivalent π θ := fun E hEm => by
    obtain ⟨A, hAm, h0⟩ := hτ_univ E hEm
    exact ⟨A, hAm, by simp [θ, h0]⟩
  exact ⟨θ, hθ_reg, hθ_prob, hθ_ac_η, hθ_ac_ν, hθ_univ⟩

end DualRetraction

section TransferMaps

variable {K Y : Type*}
  [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K]
  [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]

lemma enorm_ofReal_complex_of_nonneg {r : ℝ} (hr : 0 ≤ r) :
    ‖(r : ℂ)‖ₑ = ENNReal.ofReal r := by
  rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hr]

/-- Pullback linear isometry equivalence `Lp ℂ 1 (η.map π) ≃ₗᵢ[ℂ] Lp ℂ 1 η` for `π`-univalent `η`. -/
noncomputable def pullbackEquiv {π : C(K, Y)} {η : Measure K} [IsFiniteMeasure η]
    (huniv : IsPiUnivalent π η) :
    Lp ℂ 1 (η.map π) ≃ₗᵢ[ℂ] Lp ℂ 1 η := by
  have hmp : MeasurePreserving π η (η.map π) := ⟨π.continuous.measurable, rfl⟩
  let pb : Lp ℂ 1 (η.map π) →ₗᵢ[ℂ] Lp ℂ 1 η := Lp.compMeasurePreservingₗᵢ ℂ π hmp
  have hsurj : Function.Surjective pb := by
    intro f
    refine Lp.induction (p := 1) ENNReal.one_ne_top (motive := fun g => g ∈ Set.range pb) ?_ ?_ ?_ f
    · intro c E hEm hEfin
      obtain ⟨A, hAm, hsymm⟩ := huniv E hEm
      have hAfin : (η.map π) A ≠ ⊤ := measure_ne_top _ _
      refine ⟨indicatorConstLp 1 hAm hAfin c, ?_⟩
      rw [Lp.simpleFunc.coe_indicatorConst]
      apply Lp.ext_iff.mpr
      have hna : ∀ᵐ x ∂η, x ∉ symmDiff E (π ⁻¹' A) := by
        rw [MeasureTheory.ae_iff]; simpa using hsymm
      have hcomp_ae : (pb (indicatorConstLp 1 hAm hAfin c) : K → ℂ) =ᵐ[η]
          (indicatorConstLp 1 hAm hAfin c : Y → ℂ) ∘ π :=
        Lp.coeFn_compMeasurePreserving (indicatorConstLp 1 hAm hAfin c) hmp
      have hindA_ae : ((indicatorConstLp 1 hAm hAfin c : Y → ℂ) ∘ π) =ᵐ[η]
          fun x => A.indicator (fun _ => c) (π x) :=
        hmp.quasiMeasurePreserving.ae_eq_comp indicatorConstLp_coeFn
      filter_upwards [hcomp_ae, hindA_ae, indicatorConstLp_coeFn (p := 1) (hs := hEm) (hμs := hEfin.ne) (c := c),
        hna] with x h1 h2 h3 h4
      rw [h1, h2, h3]
      by_cases hxE : x ∈ E
      · have hxA : π x ∈ A := by
          by_contra hnot
          exact h4 (Or.inl ⟨hxE, hnot⟩)
        simp [hxE, hxA]
      · have hxA : π x ∉ A := fun hmem => h4 (Or.inr ⟨hmem, hxE⟩)
        simp [hxE, hxA]
    · rintro f₁ f₂ _ _ _ ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩
      exact ⟨u₁ + u₂, by rw [map_add, hu₁, hu₂]⟩
    · exact pb.isometry.isClosedEmbedding.isClosed_range
  exact LinearIsometryEquiv.ofSurjective pb hsurj

lemma coeFn_pullbackEquiv {π : C(K, Y)} {η : Measure K} [IsFiniteMeasure η]
    (huniv : IsPiUnivalent π η) (g : Lp ℂ 1 (η.map π)) :
    (pullbackEquiv huniv g : K → ℂ) =ᵐ[η] fun x => (g : Y → ℂ) (π x) := by
  have hmp : MeasurePreserving π η (η.map π) := ⟨π.continuous.measurable, rfl⟩
  exact Lp.coeFn_compMeasurePreserving g hmp

lemma pullbackEquiv_smulLp [CompactSpace K] [CompactSpace Y] {π : C(K, Y)} {η : Measure K}
    [IsFiniteMeasure η] (huniv : IsPiUnivalent π η) (f : C(Y, ℂ)) (g : Lp ℂ 1 (η.map π)) :
    pullbackEquiv huniv (smulLp f g) = smulLp (f.comp π) (pullbackEquiv huniv g) := by
  have hmp : MeasurePreserving π η (η.map π) := ⟨π.continuous.measurable, rfl⟩
  apply Lp.ext_iff.mpr
  have hsmul_comp : ((smulLp f g : Y → ℂ) ∘ π) =ᵐ[η] fun x => f (π x) * (g : Y → ℂ) (π x) :=
    hmp.quasiMeasurePreserving.ae_eq_comp (coeFn_smulLp f g)
  filter_upwards [coeFn_pullbackEquiv huniv (smulLp f g), hsmul_comp,
    coeFn_smulLp (f.comp π) (pullbackEquiv huniv g), coeFn_pullbackEquiv huniv g]
    with x h1 h2 h3 h4
  change (smulLp f g : Y → ℂ) (π x) = f (π x) * (g : Y → ℂ) (π x) at h2
  rw [h1, h2, h3, h4]; rfl

lemma pullbackEquiv_symm_smulLp [CompactSpace K] [CompactSpace Y] {π : C(K, Y)} {η : Measure K}
    [IsFiniteMeasure η] (huniv : IsPiUnivalent π η) (f : C(Y, ℂ)) (h : Lp ℂ 1 η) :
    (pullbackEquiv huniv).symm (smulLp (f.comp π) h) =
      smulLp f ((pullbackEquiv huniv).symm h) := by
  apply (pullbackEquiv huniv).injective
  rw [LinearIsometryEquiv.apply_symm_apply, pullbackEquiv_smulLp,
    LinearIsometryEquiv.apply_symm_apply]

omit [BorelSpace K] [BorelSpace Y] in
lemma integrable_pushToNuRaw {π : C(K, Y)} {η : Measure K} {ν : Measure Y}
    [IsFiniteMeasure η] [IsFiniteMeasure ν] (hac : η.map π ≪ ν) (g : Lp ℂ 1 (η.map π)) :
    Integrable (fun y => (((η.map π).rnDeriv ν y).toReal : ℂ) * ((Lp.aestronglyMeasurable g).mk g y)) ν := by
  let d := (η.map π).rnDeriv ν
  let g₀ : Y → ℂ := (Lp.aestronglyMeasurable g).mk g
  have hg₀_sm : StronglyMeasurable g₀ := (Lp.aestronglyMeasurable g).stronglyMeasurable_mk
  have hg₀_ae : (g : Y → ℂ) =ᵐ[η.map π] g₀ := (Lp.aestronglyMeasurable g).ae_eq_mk
  have hsm : AEStronglyMeasurable (fun y => ((d y).toReal : ℂ) * g₀ y) ν :=
    (Complex.continuous_ofReal.measurable.comp
      (Measure.measurable_rnDeriv _ _).ennreal_toReal).aestronglyMeasurable.mul
      hg₀_sm.aestronglyMeasurable
  refine ⟨hsm, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  have h1 : (∫⁻ y, ‖((d y).toReal : ℂ) * g₀ y‖ₑ ∂ν) = ∫⁻ y, d y * ‖g₀ y‖ₑ ∂ν := by
    refine lintegral_congr_ae ?_
    filter_upwards [Measure.rnDeriv_lt_top (η.map π) ν] with y hy
    rw [enorm_mul, enorm_ofReal_complex_of_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hy.ne]
  have h2 : ∫⁻ y, d y * ‖g₀ y‖ₑ ∂ν = ∫⁻ y, ‖g₀ y‖ₑ ∂(ν.withDensity d) := by
    symm
    exact lintegral_withDensity_eq_lintegral_mul ν (Measure.measurable_rnDeriv _ _) hg₀_sm.enorm
  rw [h1, h2, Measure.withDensity_rnDeriv_eq _ _ hac]
  have h3 : ∫⁻ y, ‖g₀ y‖ₑ ∂(η.map π) = ∫⁻ y, ‖(g : Y → ℂ) y‖ₑ ∂(η.map π) := by
    refine lintegral_congr_ae ?_
    filter_upwards [hg₀_ae] with y hy; rw [hy]
  rw [h3]
  exact (L1.integrable_coeFn g).2

/-- Pushforward from `Lp ℂ 1 (η.map π)` into `Lp ℂ 1 ν` when `η.map π ≪ ν`, multiplying by
the Radon-Nikodym derivative `(η.map π).rnDeriv ν`. -/
noncomputable def pushToNuFun {π : C(K, Y)} {η : Measure K} {ν : Measure Y}
    [IsFiniteMeasure η] [IsFiniteMeasure ν] (hac : η.map π ≪ ν)
    (g : Lp ℂ 1 (η.map π)) : Lp ℂ 1 ν :=
  (memLp_one_iff_integrable.mpr (integrable_pushToNuRaw hac g)).toLp _

omit [BorelSpace K] [BorelSpace Y] in
lemma coeFn_pushToNuFun {π : C(K, Y)} {η : Measure K} {ν : Measure Y}
    [IsFiniteMeasure η] [IsFiniteMeasure ν] (hac : η.map π ≪ ν) (g : Lp ℂ 1 (η.map π)) :
    ∀ᵐ y ∂ν, (pushToNuFun hac g : Y → ℂ) y =
      (((η.map π).rnDeriv ν y).toReal : ℂ) * (g : Y → ℂ) y := by
  have hmk : (pushToNuFun hac g : Y → ℂ) =ᵐ[ν]
      fun y => (((η.map π).rnDeriv ν y).toReal : ℂ) * ((Lp.aestronglyMeasurable g).mk g y) :=
    MemLp.coeFn_toLp (memLp_one_iff_integrable.mpr (integrable_pushToNuRaw hac g))
  have hae := Measure.ae_rnDeriv_ne_zero_imp_of_ae (μ := η.map π) ν
    (Lp.aestronglyMeasurable g).ae_eq_mk
  filter_upwards [hmk, hae] with y hy1 hy2
  rw [hy1]
  by_cases hd0 : (η.map π).rnDeriv ν y = 0
  · simp [hd0]
  · rw [hy2 hd0]

omit [BorelSpace K] [BorelSpace Y] in
lemma norm_pushToNuFun {π : C(K, Y)} {η : Measure K} {ν : Measure Y}
    [IsFiniteMeasure η] [IsFiniteMeasure ν] (hac : η.map π ≪ ν) (g : Lp ℂ 1 (η.map π)) :
    ‖pushToNuFun hac g‖ = ‖g‖ := by
  rw [L1.norm_eq_integral_norm, L1.norm_eq_integral_norm]
  have h1 : ∫ y, ‖(pushToNuFun hac g : Y → ℂ) y‖ ∂ν =
      ∫ y, ((η.map π).rnDeriv ν y).toReal • ‖(g : Y → ℂ) y‖ ∂ν := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_pushToNuFun hac g] with y hy
    rw [hy, norm_mul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg, smul_eq_mul]
  rw [h1, ← integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv _ _)
    (Measure.rnDeriv_lt_top _ _), Measure.withDensity_rnDeriv_eq _ _ hac]

noncomputable def pushToNu {π : C(K, Y)} {η : Measure K} {ν : Measure Y}
    [IsFiniteMeasure η] [IsFiniteMeasure ν] (hac : η.map π ≪ ν) :
    Lp ℂ 1 (η.map π) →ₗᵢ[ℂ] Lp ℂ 1 ν where
  toFun := pushToNuFun hac
  map_add' g₁ g₂ := by
    apply Lp.ext_iff.mpr
    have hae := Measure.ae_rnDeriv_ne_zero_imp_of_ae (μ := η.map π) ν (Lp.coeFn_add g₁ g₂)
    filter_upwards [coeFn_pushToNuFun hac (g₁ + g₂),
      Lp.coeFn_add (pushToNuFun hac g₁) (pushToNuFun hac g₂),
      coeFn_pushToNuFun hac g₁, coeFn_pushToNuFun hac g₂, hae] with y h1 h2 h3 h4 h5
    rw [h1, h2, Pi.add_apply, h3, h4]
    by_cases hd0 : (η.map π).rnDeriv ν y = 0
    · simp [hd0]
    · rw [h5 hd0, Pi.add_apply, mul_add]
  map_smul' c g := by
    apply Lp.ext_iff.mpr
    simp only [RingHom.id_apply]
    have hae := Measure.ae_rnDeriv_ne_zero_imp_of_ae (μ := η.map π) ν (Lp.coeFn_smul c g)
    filter_upwards [coeFn_pushToNuFun hac (c • g),
      Lp.coeFn_smul c (pushToNuFun hac g), coeFn_pushToNuFun hac g, hae] with y h1 h2 h3 h4
    rw [h1, h2, Pi.smul_apply, h3]
    by_cases hd0 : (η.map π).rnDeriv ν y = 0
    · simp [hd0]
    · rw [h4 hd0, Pi.smul_apply, smul_eq_mul, smul_eq_mul]; ring
  norm_map' := norm_pushToNuFun hac

omit [BorelSpace K] in
lemma pushToNu_smulLp [CompactSpace Y] {π : C(K, Y)} {η : Measure K} {ν : Measure Y}
    [IsFiniteMeasure η] [IsFiniteMeasure ν] (hac : η.map π ≪ ν)
    (f : C(Y, ℂ)) (g : Lp ℂ 1 (η.map π)) :
    pushToNu hac (smulLp f g) = smulLp f (pushToNu hac g) := by
  apply Lp.ext_iff.mpr
  have hae := Measure.ae_rnDeriv_ne_zero_imp_of_ae (μ := η.map π) ν (coeFn_smulLp f g)
  filter_upwards [coeFn_pushToNuFun hac (smulLp f g), coeFn_smulLp f (pushToNu hac g),
    coeFn_pushToNuFun hac g, hae] with y h1 h2 h3 h4
  change (pushToNuFun hac (smulLp f g) : Y → ℂ) y = (smulLp f (pushToNu hac g) : Y → ℂ) y
  rw [h1, h2]
  change (((η.map π).rnDeriv ν y).toReal : ℂ) * (smulLp f g : Y → ℂ) y =
    f y * (pushToNuFun hac g : Y → ℂ) y
  rw [h3]
  by_cases hd0 : (η.map π).rnDeriv ν y = 0
  · simp [hd0]
  · rw [h4 hd0]; ring

omit [BorelSpace K] [BorelSpace Y] in
lemma pushToNu_ae_support {π : C(K, Y)} {η : Measure K} {ν : Measure Y}
    [IsFiniteMeasure η] [IsFiniteMeasure ν] (hac : η.map π ≪ ν) (g : Lp ℂ 1 (η.map π)) :
    ∀ᵐ y ∂ν, y ∉ pushSupp π η ν → (pushToNu hac g : Y → ℂ) y = 0 := by
  filter_upwards [coeFn_pushToNuFun hac g] with y hy hnot
  have hd0 : (η.map π).rnDeriv ν y = 0 := by
    by_contra hne
    exact hnot (pos_iff_ne_zero.mpr hne)
  change (pushToNuFun hac g : Y → ℂ) y = 0
  rw [hy, hd0]; simp

omit [BorelSpace K] [BorelSpace Y] in
lemma integrable_pullFromNuRaw {π : C(K, Y)} {η : Measure K} {ν : Measure Y}
    [IsFiniteMeasure η] [IsFiniteMeasure ν] (hac : η.map π ≪ ν) (u : Lp ℂ 1 ν) :
    Integrable (fun y => if (η.map π).rnDeriv ν y = 0 then 0
      else (((((η.map π).rnDeriv ν y).toReal)⁻¹ : ℝ) : ℂ) * ((Lp.aestronglyMeasurable u).mk u y))
      (η.map π) := by
  let d := (η.map π).rnDeriv ν
  let u₀ : Y → ℂ := (Lp.aestronglyMeasurable u).mk u
  have hu₀_sm : StronglyMeasurable u₀ := (Lp.aestronglyMeasurable u).stronglyMeasurable_mk
  have hu₀_ae : (u : Y → ℂ) =ᵐ[ν] u₀ := (Lp.aestronglyMeasurable u).ae_eq_mk
  let fn : Y → ℂ := fun y => if d y = 0 then 0 else ((((d y).toReal)⁻¹ : ℝ) : ℂ) * u₀ y
  have hfn_sm : StronglyMeasurable fn := by
    refine StronglyMeasurable.ite (measurableSet_eq_fun (Measure.measurable_rnDeriv _ _) measurable_const)
      stronglyMeasurable_const ?_
    exact (Complex.continuous_ofReal.measurable.comp
      (Measure.measurable_rnDeriv _ _).ennreal_toReal.inv).stronglyMeasurable.mul hu₀_sm
  refine ⟨hfn_sm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  have hdens : ∫⁻ y, ‖fn y‖ₑ ∂(η.map π) = ∫⁻ y, d y * ‖fn y‖ₑ ∂ν := by
    have h1 := lintegral_withDensity_eq_lintegral_mul ν (Measure.measurable_rnDeriv (η.map π) ν) hfn_sm.enorm
    rw [Measure.withDensity_rnDeriv_eq _ _ hac] at h1
    exact h1
  rw [hdens]
  have hle : ∫⁻ y, d y * ‖fn y‖ₑ ∂ν ≤ ∫⁻ y, ‖(u : Y → ℂ) y‖ₑ ∂ν := by
    refine lintegral_mono_ae ?_
    filter_upwards [Measure.rnDeriv_lt_top (η.map π) ν, hu₀_ae] with y hdt hyu
    dsimp only [fn]
    split_ifs with hd0
    · simp [hd0]
    · have hdt' : d y ≠ ∞ := hdt.ne
      have hd_pos : 0 < (d y).toReal := ENNReal.toReal_pos hd0 hdt'
      have hmul : d y * ENNReal.ofReal (d y).toReal⁻¹ = 1 := by
        calc d y * ENNReal.ofReal (d y).toReal⁻¹
            = ENNReal.ofReal (d y).toReal * ENNReal.ofReal (d y).toReal⁻¹ := by
                rw [ENNReal.ofReal_toReal hdt']
          _ = ENNReal.ofReal ((d y).toReal * (d y).toReal⁻¹) :=
                (ENNReal.ofReal_mul hd_pos.le).symm
          _ = 1 := by rw [mul_inv_cancel₀ hd_pos.ne', ENNReal.ofReal_one]
      rw [enorm_mul, enorm_ofReal_complex_of_nonneg (inv_nonneg.mpr hd_pos.le), ← mul_assoc,
        hmul, one_mul, ← hyu]
  exact hle.trans_lt (L1.integrable_coeFn u).2

/-- Inverse transfer from `Lp ℂ 1 ν` to `Lp ℂ 1 (η.map π)` dividing by `(η.map π).rnDeriv ν`. -/
noncomputable def pullFromNuFun {π : C(K, Y)} {η : Measure K} {ν : Measure Y}
    [IsFiniteMeasure η] [IsFiniteMeasure ν] (hac : η.map π ≪ ν)
    (u : Lp ℂ 1 ν) : Lp ℂ 1 (η.map π) :=
  (memLp_one_iff_integrable.mpr (integrable_pullFromNuRaw hac u)).toLp _

omit [BorelSpace K] [BorelSpace Y] in
lemma coeFn_pullFromNuFun {π : C(K, Y)} {η : Measure K} {ν : Measure Y}
    [IsFiniteMeasure η] [IsFiniteMeasure ν] (hac : η.map π ≪ ν) (u : Lp ℂ 1 ν) :
    ∀ᵐ y ∂(η.map π), (pullFromNuFun hac u : Y → ℂ) y =
      (((((η.map π).rnDeriv ν y).toReal)⁻¹ : ℝ) : ℂ) * (u : Y → ℂ) y := by
  have h1 : (pullFromNuFun hac u : Y → ℂ) =ᵐ[η.map π]
      fun y => if (η.map π).rnDeriv ν y = 0 then 0
        else (((((η.map π).rnDeriv ν y).toReal)⁻¹ : ℝ) : ℂ) * ((Lp.aestronglyMeasurable u).mk u y) :=
    MemLp.coeFn_toLp (memLp_one_iff_integrable.mpr (integrable_pullFromNuRaw hac u))
  filter_upwards [h1, Measure.rnDeriv_pos hac, hac (Lp.aestronglyMeasurable u).ae_eq_mk]
    with y hy1 hpos hyu
  rw [hy1, if_neg hpos.ne', ← hyu]

omit [BorelSpace K] [BorelSpace Y] in
lemma norm_pullFromNuFun_le {π : C(K, Y)} {η : Measure K} {ν : Measure Y}
    [IsFiniteMeasure η] [IsFiniteMeasure ν] (hac : η.map π ≪ ν) (u : Lp ℂ 1 ν) :
    ‖pullFromNuFun hac u‖ ≤ ‖u‖ := by
  rw [L1.norm_eq_integral_norm, L1.norm_eq_integral_norm]
  let f : Y → ℝ := fun y => ‖(pullFromNuFun hac u : Y → ℂ) y‖
  have hmeas_eq : ∫ y, f y ∂(η.map π) =
      ∫ y, ((η.map π).rnDeriv ν y).toReal • f y ∂ν := by
    have h1 := integral_withDensity_eq_integral_toReal_smul (μ := ν)
      (Measure.measurable_rnDeriv (η.map π) ν) (Measure.rnDeriv_lt_top _ _) f
    rw [Measure.withDensity_rnDeriv_eq _ _ hac] at h1
    exact h1
  change ∫ y, f y ∂(η.map π) ≤ _
  rw [hmeas_eq]
  have hint_lhs : Integrable (fun y => ((η.map π).rnDeriv ν y).toReal • f y) ν := by
    have h1 : Integrable f (ν.withDensity ((η.map π).rnDeriv ν)) := by
      rw [Measure.withDensity_rnDeriv_eq _ _ hac]
      exact (L1.integrable_coeFn (pullFromNuFun hac u)).norm
    exact (integrable_withDensity_iff_integrable_smul₀' (Measure.measurable_rnDeriv _ _).aemeasurable
      (Measure.rnDeriv_lt_top _ _)).mp h1
  refine integral_mono_ae hint_lhs (L1.integrable_coeFn u).norm ?_
  have hae := Measure.ae_rnDeriv_ne_zero_imp_of_ae (μ := η.map π) ν (coeFn_pullFromNuFun hac u)
  filter_upwards [hae, Measure.rnDeriv_lt_top (η.map π) ν] with y hy hdt
  dsimp only [f]
  by_cases hd0 : (η.map π).rnDeriv ν y = 0
  · simp [hd0, norm_nonneg]
  · have hpos : 0 < ((η.map π).rnDeriv ν y).toReal := ENNReal.toReal_pos hd0 hdt.ne
    rw [hy hd0, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
      smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]

noncomputable def pullFromNu {π : C(K, Y)} {η : Measure K} {ν : Measure Y}
    [IsFiniteMeasure η] [IsFiniteMeasure ν] (hac : η.map π ≪ ν) :
    Lp ℂ 1 ν →L[ℂ] Lp ℂ 1 (η.map π) :=
  LinearMap.mkContinuous
    { toFun := pullFromNuFun hac
      map_add' := fun u₁ u₂ => by
        apply Lp.ext_iff.mpr
        filter_upwards [coeFn_pullFromNuFun hac (u₁ + u₂),
          Lp.coeFn_add (pullFromNuFun hac u₁) (pullFromNuFun hac u₂),
          coeFn_pullFromNuFun hac u₁, coeFn_pullFromNuFun hac u₂,
          hac (Lp.coeFn_add u₁ u₂)] with y h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply, mul_add]
      map_smul' := fun c u => by
        apply Lp.ext_iff.mpr
        simp only [RingHom.id_apply]
        filter_upwards [coeFn_pullFromNuFun hac (c • u),
          Lp.coeFn_smul c (pullFromNuFun hac u), coeFn_pullFromNuFun hac u,
          hac (Lp.coeFn_smul c u)] with y h1 h2 h3 h4
        rw [h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply, smul_eq_mul, smul_eq_mul]; ring }
    1 fun u => by rw [one_mul]; exact norm_pullFromNuFun_le hac u

omit [BorelSpace K] [BorelSpace Y] in
lemma pullFromNu_pushToNu {π : C(K, Y)} {η : Measure K} {ν : Measure Y}
    [IsFiniteMeasure η] [IsFiniteMeasure ν] (hac : η.map π ≪ ν) (g : Lp ℂ 1 (η.map π)) :
    pullFromNu hac (pushToNu hac g) = g := by
  apply Lp.ext_iff.mpr
  filter_upwards [coeFn_pullFromNuFun hac (pushToNu hac g),
    hac (coeFn_pushToNuFun hac g), Measure.rnDeriv_pos hac,
    hac (Measure.rnDeriv_lt_top (η.map π) ν)] with y h1 h2 hpos hlt
  change (pullFromNuFun hac (pushToNu hac g) : Y → ℂ) y = (g : Y → ℂ) y
  rw [h1]
  change (((((η.map π).rnDeriv ν y).toReal)⁻¹ : ℝ) : ℂ) * (pushToNuFun hac g : Y → ℂ) y = _
  rw [h2]
  have htr : 0 < ((η.map π).rnDeriv ν y).toReal := ENNReal.toReal_pos hpos.ne' hlt.ne
  rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ htr.ne', Complex.ofReal_one, one_mul]

omit [BorelSpace K] in
lemma pullFromNu_smulLp [CompactSpace Y] {π : C(K, Y)} {η : Measure K} {ν : Measure Y}
    [IsFiniteMeasure η] [IsFiniteMeasure ν] (hac : η.map π ≪ ν)
    (f : C(Y, ℂ)) (u : Lp ℂ 1 ν) :
    pullFromNu hac (smulLp f u) = smulLp f (pullFromNu hac u) := by
  apply Lp.ext_iff.mpr
  filter_upwards [coeFn_pullFromNuFun hac (smulLp f u), coeFn_smulLp f (pullFromNu hac u),
    coeFn_pullFromNuFun hac u, hac (coeFn_smulLp f u)] with y h1 h2 h3 h4
  change (pullFromNuFun hac (smulLp f u) : Y → ℂ) y = (smulLp f (pullFromNu hac u) : Y → ℂ) y
  rw [h1, h2]
  change (((((η.map π).rnDeriv ν y).toReal)⁻¹ : ℝ) : ℂ) * (smulLp f u : Y → ℂ) y =
    f y * (pullFromNuFun hac u : Y → ℂ) y
  rw [h3, h4]; ring

/-- Combined `C(Y, ℂ)`-equivariant isometric transfer `Lp ℂ 1 η →ₗᵢ[ℂ] Lp ℂ 1 ν`. -/
noncomputable def toY {π : C(K, Y)} {η : Measure K} {ν : Measure Y}
    [IsFiniteMeasure η] [IsFiniteMeasure ν] (hac : η.map π ≪ ν) (huniv : IsPiUnivalent π η) :
    Lp ℂ 1 η →ₗᵢ[ℂ] Lp ℂ 1 ν :=
  (pushToNu hac).comp (pullbackEquiv huniv).symm.toLinearIsometry

/-- Combined `C(Y, ℂ)`-equivariant contractive inverse `Lp ℂ 1 ν →L[ℂ] Lp ℂ 1 η`. -/
noncomputable def ofY {π : C(K, Y)} {η : Measure K} {ν : Measure Y}
    [IsFiniteMeasure η] [IsFiniteMeasure ν] (hac : η.map π ≪ ν) (huniv : IsPiUnivalent π η) :
    Lp ℂ 1 ν →L[ℂ] Lp ℂ 1 η :=
  (pullbackEquiv huniv).toLinearIsometry.toContinuousLinearMap.comp (pullFromNu hac)

lemma ofY_toY {π : C(K, Y)} {η : Measure K} {ν : Measure Y}
    [IsFiniteMeasure η] [IsFiniteMeasure ν] (hac : η.map π ≪ ν) (huniv : IsPiUnivalent π η)
    (h : Lp ℂ 1 η) :
    ofY hac huniv (toY hac huniv h) = h := by
  dsimp only [ofY, toY, ContinuousLinearMap.comp_apply, LinearIsometry.comp_apply]
  change (pullbackEquiv huniv) (pullFromNu hac (pushToNu hac ((pullbackEquiv huniv).symm h))) = h
  rw [pullFromNu_pushToNu, LinearIsometryEquiv.apply_symm_apply]

lemma norm_ofY_le {π : C(K, Y)} {η : Measure K} {ν : Measure Y}
    [IsFiniteMeasure η] [IsFiniteMeasure ν] (hac : η.map π ≪ ν) (huniv : IsPiUnivalent π η)
    (u : Lp ℂ 1 ν) :
    ‖ofY hac huniv u‖ ≤ ‖u‖ := by
  dsimp only [ofY, ContinuousLinearMap.comp_apply]
  change ‖(pullbackEquiv huniv) (pullFromNu hac u)‖ ≤ ‖u‖
  rw [LinearIsometryEquiv.norm_map]
  exact norm_pullFromNuFun_le hac u

lemma toY_smulLp [CompactSpace K] [CompactSpace Y] {π : C(K, Y)} {η : Measure K} {ν : Measure Y}
    [IsFiniteMeasure η] [IsFiniteMeasure ν] (hac : η.map π ≪ ν) (huniv : IsPiUnivalent π η)
    (f : C(Y, ℂ)) (h : Lp ℂ 1 η) :
    toY hac huniv (smulLp (f.comp π) h) = smulLp f (toY hac huniv h) := by
  dsimp only [toY, LinearIsometry.comp_apply]
  change pushToNu hac ((pullbackEquiv huniv).symm (smulLp (f.comp π) h)) =
    smulLp f (pushToNu hac ((pullbackEquiv huniv).symm h))
  rw [pullbackEquiv_symm_smulLp, pushToNu_smulLp]

lemma ofY_smulLp [CompactSpace K] [CompactSpace Y] {π : C(K, Y)} {η : Measure K} {ν : Measure Y}
    [IsFiniteMeasure η] [IsFiniteMeasure ν] (hac : η.map π ≪ ν) (huniv : IsPiUnivalent π η)
    (f : C(Y, ℂ)) (u : Lp ℂ 1 ν) :
    ofY hac huniv (smulLp f u) = smulLp (f.comp π) (ofY hac huniv u) := by
  dsimp only [ofY, ContinuousLinearMap.comp_apply]
  change (pullbackEquiv huniv) (pullFromNu hac (smulLp f u)) =
    smulLp (f.comp π) ((pullbackEquiv huniv) (pullFromNu hac u))
  rw [pullFromNu_smulLp, pullbackEquiv_smulLp]

lemma toY_ae_support {π : C(K, Y)} {η : Measure K} {ν : Measure Y}
    [IsFiniteMeasure η] [IsFiniteMeasure ν] (hac : η.map π ≪ ν) (huniv : IsPiUnivalent π η)
    (h : Lp ℂ 1 η) :
    ∀ᵐ y ∂ν, y ∉ pushSupp π η ν → (toY hac huniv h : Y → ℂ) y = 0 :=
  pushToNu_ae_support hac _

end TransferMaps

section RetractionConstruction

variable {K Y : Type*}
  [TopologicalSpace K] [CompactSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K]
  [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]

omit [CompactSpace Y] [T2Space Y] [BorelSpace Y] in
/-- Maximal pairwise mutually singular family of regular probability measures on `Y`. -/
lemma exists_maximal_prob_family_Y :
    ∃ ℐ : Set (Measure Y),
      (∀ ν ∈ ℐ, ν.Regular ∧ IsProbabilityMeasure ν) ∧
      ℐ.Pairwise (· ⟂ₘ ·) ∧
      ∀ ρ : Measure Y, ρ.Regular → IsFiniteMeasure ρ → (∀ ν ∈ ℐ, ρ ⟂ₘ ν) → ρ = 0 := by
  let S : Set (Set (Measure Y)) :=
    { F | (∀ ν ∈ F, ν.Regular ∧ IsProbabilityMeasure ν) ∧ F.Pairwise (· ⟂ₘ ·) }
  obtain ⟨ℐ, hℐ_max⟩ := zorn_subset S fun c hcS hchain => by
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
    · rintro ν ⟨s, hs, hνs⟩
      exact (hcS hs).1 ν hνs
    · rintro ν₁ ⟨s₁, hs₁, hν₁⟩ ν₂ ⟨s₂, hs₂, hν₂⟩ hne
      rcases hchain.total hs₁ hs₂ with hsub | hsub
      · exact (hcS hs₂).2 (hsub hν₁) hν₂ hne
      · exact (hcS hs₁).2 hν₁ (hsub hν₂) hne
  refine ⟨ℐ, hℐ_max.prop.1, hℐ_max.prop.2, ?_⟩
  intro ρ hρ_reg hρ_fin hρ_sing
  by_contra hρ0
  have hpos : 0 < ρ Set.univ := pos_iff_ne_zero.mpr (mt Measure.measure_univ_eq_zero.mp hρ0)
  have hfin : ρ Set.univ ≠ ⊤ := measure_ne_top ρ Set.univ
  let ρ' : Measure Y := (ρ Set.univ)⁻¹ • ρ
  have hρ'_reg : ρ'.Regular := Measure.Regular.smul (ENNReal.inv_ne_top.mpr hpos.ne')
  have hρ'_prob : IsProbabilityMeasure ρ' := ⟨by simp [ρ', ENNReal.inv_mul_cancel hpos.ne' hfin]⟩
  have hρ'_sing : ∀ ν ∈ ℐ, ρ' ⟂ₘ ν := fun ν hν => (hρ_sing ν hν).smul _
  have hρ'_notmem : ρ' ∉ ℐ := fun hmem => by
    have h0 := (Measure.MutuallySingular.self_iff ρ').mp (hρ'_sing ρ' hmem)
    have h1 : ρ' Set.univ = 1 := hρ'_prob.measure_univ
    rw [h0] at h1; simp at h1
  have hins : insert ρ' ℐ ∈ S := by
    refine ⟨?_, ?_⟩
    · rintro ν (rfl | hν)
      · exact ⟨hρ'_reg, hρ'_prob⟩
      · exact hℐ_max.prop.1 ν hν
    · rintro ν₁ (rfl | hν₁) ν₂ (rfl | hν₂) hne
      · exact False.elim (hne rfl)
      · exact hρ'_sing ν₂ hν₂
      · exact (hρ'_sing ν₁ hν₁).symm
      · exact hℐ_max.prop.2 hν₁ hν₂ hne
  have heq : ℐ = insert ρ' ℐ := hℐ_max.eq_of_subset hins (Set.subset_insert _ _)
  exact hρ'_notmem (heq ▸ Set.mem_insert _ _)

omit [CompactSpace K] [CompactSpace Y] in
/-- For a regular probability measure `ν` on `Y`, maximal pairwise mutually singular family of
`π`-univalent regular probability measures on `K` whose pushforward is `≪ ν`. -/
lemma exists_maximal_piUnivalent_family {π : C(K, Y)} {N : ℕ}
    (hfib : ∀ (y : Y) (x : Fin (N + 1) → K), Function.Injective x → (∀ i, π (x i) = y) → False)
    (ν : Measure Y) [IsFiniteMeasure ν] :
    ∃ 𝒥 : Set (Measure K),
      (∀ η ∈ 𝒥, η.Regular ∧ IsProbabilityMeasure η ∧ η.map π ≪ ν ∧ IsPiUnivalent π η) ∧
      𝒥.Pairwise (· ⟂ₘ ·) ∧
      ∀ ρ : Measure K, ρ.Regular → IsFiniteMeasure ρ → ρ.map π ≪ ν →
        (∀ η ∈ 𝒥, ρ ⟂ₘ η) → ρ = 0 := by
  let S : Set (Set (Measure K)) :=
    { F | (∀ η ∈ F, η.Regular ∧ IsProbabilityMeasure η ∧ η.map π ≪ ν ∧ IsPiUnivalent π η) ∧
      F.Pairwise (· ⟂ₘ ·) }
  obtain ⟨𝒥, h𝒥_max⟩ := zorn_subset S fun c hcS hchain => by
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
    · rintro η ⟨s, hs, hηs⟩
      exact (hcS hs).1 η hηs
    · rintro η₁ ⟨s₁, hs₁, hη₁⟩ η₂ ⟨s₂, hs₂, hη₂⟩ hne
      rcases hchain.total hs₁ hs₂ with hsub | hsub
      · exact (hcS hs₂).2 (hsub hη₁) hη₂ hne
      · exact (hcS hs₁).2 hη₁ (hsub hη₂) hne
  refine ⟨𝒥, h𝒥_max.prop.1, h𝒥_max.prop.2, ?_⟩
  intro ρ hρ_reg hρ_fin hρ_ac hρ_sing
  by_contra hρ0
  obtain ⟨θ, hθ_reg, hθ_prob, hθ_ac_ρ, hθ_ac_ν, hθ_univ⟩ := exists_piUnivalent_le hfib hρ0 hρ_ac
  have hθ_sing : ∀ η ∈ 𝒥, θ ⟂ₘ η := fun η hη =>
    (hρ_sing η hη).mono_ac hθ_ac_ρ Measure.AbsolutelyContinuous.rfl
  have hθ_notmem : θ ∉ 𝒥 := fun hmem => by
    have h0 := (Measure.MutuallySingular.self_iff θ).mp (hθ_sing θ hmem)
    have h1 : θ Set.univ = 1 := hθ_prob.measure_univ
    rw [h0] at h1; simp at h1
  have hins : insert θ 𝒥 ∈ S := by
    refine ⟨?_, ?_⟩
    · rintro η (rfl | hη)
      · exact ⟨hθ_reg, hθ_prob, hθ_ac_ν, hθ_univ⟩
      · exact h𝒥_max.prop.1 η hη
    · rintro η₁ (rfl | hη₁) η₂ (rfl | hη₂) hne
      · exact False.elim (hne rfl)
      · exact hθ_sing η₂ hη₂
      · exact (hθ_sing η₁ hη₁).symm
      · exact h𝒥_max.prop.2 hη₁ hη₂ hne
  have heq : 𝒥 = insert θ 𝒥 := h𝒥_max.eq_of_subset hins (Set.subset_insert _ _)
  exact hθ_notmem (heq ▸ Set.mem_insert _ _)

omit [CompactSpace K] [CompactSpace Y] in
/-- Any pairwise mutually singular family of regular probability measures on `K` pushing forward
to `≪ ν` is countable when `π` has fibers of size `≤ N`. -/
lemma countable_of_fiber_bound {π : C(K, Y)} {N : ℕ}
    (hfib : ∀ (y : Y) (x : Fin (N + 1) → K), Function.Injective x → (∀ i, π (x i) = y) → False)
    {ν : Measure Y} [IsProbabilityMeasure ν]
    {𝒥 : Set (Measure K)}
    (h𝒥_prop : ∀ η ∈ 𝒥, η.Regular ∧ IsProbabilityMeasure η ∧ η.map π ≪ ν)
    (h𝒥_pair : 𝒥.Pairwise (· ⟂ₘ ·)) :
    𝒥.Countable := by
  classical
  let slice : ℕ → Set (Measure K) := fun k =>
    { η ∈ 𝒥 | (1 : ℝ) / ((k : ℝ) + 1) < (ν (pushSupp π η ν)).toReal }
  have hcov : 𝒥 = ⋃ k : ℕ, slice k := by
    ext η
    simp only [Set.mem_iUnion, slice, Set.mem_ofPred_eq]
    constructor
    · intro hη
      have hprob := (h𝒥_prop η hη).2.1
      have hη0 : η ≠ 0 := fun h0 => by
        have h1 := hprob.measure_univ; rw [h0] at h1; simp at h1
      have hpos := measure_pushSupp_pos_of_ne_zero hη0 (h𝒥_prop η hη).2.2
      have hposR : 0 < (ν (pushSupp π η ν)).toReal :=
        ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hposR
      exact ⟨k, hη, hk⟩
    · rintro ⟨_, hη, _⟩; exact hη
  rw [hcov]
  refine Set.countable_iUnion fun k => (?_ : (slice k).Finite).countable
  by_contra hinf
  have hinf' : (slice k).Infinite := hinf
  obtain ⟨F, hFsub, hFcard⟩ := hinf'.exists_subset_card_eq (N * (k + 1) + 1)
  have hF_prop : ∀ η ∈ F, η.Regular ∧ IsProbabilityMeasure η ∧ η.map π ≪ ν := fun η hη =>
    h𝒥_prop η (hFsub hη).1
  have hbad0 : ν { y : Y | N < (F.filter fun η => y ∈ pushSupp π η ν).card } = 0 := by
    let bad : Set Y := ⋃ G ∈ F.powersetCard (N + 1), ⋂ η ∈ G, pushSupp π η ν
    have hsub : { y : Y | N < (F.filter fun η => y ∈ pushSupp π η ν).card } ⊆ bad := by
      intro y hy
      have hle : N + 1 ≤ (F.filter fun η => y ∈ pushSupp π η ν).card := hy
      obtain ⟨G, hGsub, hGcard⟩ := Finset.exists_subset_card_eq hle
      refine Set.mem_iUnion₂.mpr ⟨G, Finset.mem_powersetCard.mpr ⟨hGsub.trans (Finset.filter_subset _ _), hGcard⟩, ?_⟩
      refine Set.mem_iInter₂.mpr fun η hηG => (Finset.mem_filter.mp (hGsub hηG)).2
    refine measure_mono_null hsub ?_
    refine (measure_biUnion_null_iff (F.powersetCard (N + 1)).countable_toSet).mpr fun G hG => ?_
    rcases Finset.mem_powersetCard.mp hG with ⟨hGF, hGcard⟩
    let e : Fin (N + 1) ≃ G := (Finset.equivFinOfCardEq hGcard).symm
    let σ : Fin (N + 1) → Measure K := fun i => (e i).val
    have : ∀ i, (σ i).Regular := fun i => (hF_prop (σ i) (hGF (e i).prop)).1
    have : ∀ i, IsFiniteMeasure (σ i) := fun i => by
      have := (hF_prop (σ i) (hGF (e i).prop)).2.1; infer_instance
    have hσ_pair : Pairwise fun i j => σ i ⟂ₘ σ j := fun i j hij =>
      h𝒥_pair (hFsub (hGF (e i).prop)).1 (hFsub (hGF (e j).prop)).1
        (fun heq => hij (e.injective (Subtype.ext heq)))
    have hσ_ac : ∀ i, (σ i).map π ≪ ν := fun i => (hF_prop (σ i) (hGF (e i).prop)).2.2
    have heq : (⋂ η ∈ G, pushSupp π η ν) = ⋂ i : Fin (N + 1), pushSupp π (σ i) ν := by
      ext y
      simp only [Set.mem_iInter]
      exact ⟨fun h i => h (e i).val (e i).prop,
        fun h η hη => by
          have := h (e.symm ⟨η, hη⟩)
          simpa [σ] using this⟩
    rw [heq]
    exact overlap_le_N hfib σ hσ_pair hσ_ac
  have hind_int : ∀ η ∈ F, Integrable ((pushSupp π η ν).indicator (1 : Y → ℝ)) ν :=
    fun η _ => (integrableOn_const (hs := measure_ne_top _ _)).integrable_indicator
      (measurableSet_pushSupp π η ν)
  have hsum_eq : ∑ η ∈ F, (ν (pushSupp π η ν)).toReal =
      ∫ y, ((F.filter fun η => y ∈ pushSupp π η ν).card : ℝ) ∂ν := by
    have h1 : ∀ η ∈ F, (ν (pushSupp π η ν)).toReal =
        ∫ y, (pushSupp π η ν).indicator (1 : Y → ℝ) y ∂ν := fun η _ => by
      rw [integral_indicator_one (measurableSet_pushSupp π η ν), measureReal_def]
    rw [Finset.sum_congr rfl h1, ← integral_finsetSum F hind_int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp only
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun η _ => ?_
    by_cases hy : y ∈ pushSupp π η ν <;> simp [hy]
  have hsum_le : ∑ η ∈ F, (ν (pushSupp π η ν)).toReal ≤ N := by
    rw [hsum_eq]
    have hae_le : ∀ᵐ y ∂ν, ((F.filter fun η => y ∈ pushSupp π η ν).card : ℝ) ≤ (N : ℝ) := by
      have hnot : ∀ᵐ y ∂ν, ¬ (N < (F.filter fun η => y ∈ pushSupp π η ν).card) := by
        rw [MeasureTheory.ae_iff]; simpa using hbad0
      filter_upwards [hnot] with y hy
      exact_mod_cast le_of_not_gt hy
    have hint_card : Integrable (fun y => ((F.filter fun η => y ∈ pushSupp π η ν).card : ℝ)) ν := by
      have heq : (fun y => ((F.filter fun η => y ∈ pushSupp π η ν).card : ℝ)) =
          fun y => ∑ η ∈ F, (pushSupp π η ν).indicator (1 : Y → ℝ) y := by
        ext y
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun η _ => ?_
        by_cases hy : y ∈ pushSupp π η ν <;> simp [hy]
      rw [heq]
      exact integrable_finsetSum F hind_int
    calc ∫ y, ((F.filter fun η => y ∈ pushSupp π η ν).card : ℝ) ∂ν
        ≤ ∫ _ : Y, (N : ℝ) ∂ν := integral_mono_ae hint_card (integrable_const _) hae_le
      _ = (N : ℝ) := by simp [measureReal_def]
  have hsum_gt : (F.card : ℝ) * ((1 : ℝ) / ((k : ℝ) + 1)) < ∑ η ∈ F, (ν (pushSupp π η ν)).toReal := by
    have hFne : F.Nonempty := Finset.card_pos.mp (by omega)
    calc (F.card : ℝ) * ((1 : ℝ) / ((k : ℝ) + 1))
        = ∑ _ ∈ F, ((1 : ℝ) / ((k : ℝ) + 1)) := by simp
      _ < ∑ η ∈ F, (ν (pushSupp π η ν)).toReal :=
          Finset.sum_lt_sum_of_nonempty hFne fun η hη => (hFsub hη).2
  rw [hFcard] at hsum_gt
  have hposk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hlt1 : ((N * (k + 1) + 1 : ℕ) : ℝ) / ((k : ℝ) + 1) < (N : ℝ) := by
    have hcomb : ((N * (k + 1) + 1 : ℕ) : ℝ) * ((1 : ℝ) / ((k : ℝ) + 1)) < (N : ℝ) :=
      lt_of_lt_of_le hsum_gt hsum_le
    rwa [mul_one_div] at hcomb
  rw [div_lt_iff₀ hposk] at hlt1
  push_cast at hlt1
  linarith

/-- Build the `C(Y, ℂ)`-equivariant retraction `(J, P)` from a maximal mutually singular
decomposition `(ℐ, 𝒥)` and an `N`-coloring `T` of the pushforward supports. -/
lemma retraction_of_coloring (π : C(K, Y)) {N : ℕ}
    {ℐ : Type*} (νF : ℐ → Measure Y)
    [∀ i, (νF i).Regular] [∀ i, IsFiniteMeasure (νF i)]
    (hℐ_pair : Pairwise fun i₁ i₂ => νF i₁ ⟂ₘ νF i₂)
    {𝒥 : ℐ → Type*} (ηF : ∀ i, 𝒥 i → Measure K)
    [∀ i j, (ηF i j).Regular] [∀ i j, IsFiniteMeasure (ηF i j)]
    (hp_ac : ∀ i j, (ηF i j).map π ≪ νF i)
    (hp_univ : ∀ i j, IsPiUnivalent π (ηF i j))
    (hIdx_pair : Pairwise fun p₁ p₂ : Σ i, 𝒥 i => ηF p₁.1 p₁.2 ⟂ₘ ηF p₂.1 p₂.2)
    (hIdx_max : ∀ ρ : Measure K, ρ.Regular → IsFiniteMeasure ρ →
      (∀ p : Σ i, 𝒥 i, ρ ⟂ₘ ηF p.1 p.2) → ρ = 0)
    (Z : ℐ → Set Y) (hZ0 : ∀ i, νF i (Z i) = 0)
    (T : (Σ i, 𝒥 i) → Fin N → Set Y)
    (hTm : ∀ p j, MeasurableSet (T p j))
    (hT_disj_η : ∀ (i : ℐ) (j : Fin N) (η₁ η₂ : 𝒥 i), η₁ ≠ η₂ → Disjoint (T ⟨i, η₁⟩ j) (T ⟨i, η₂⟩ j))
    (hT_disj_j : ∀ p, Pairwise fun j₁ j₂ : Fin N => Disjoint (T p j₁) (T p j₂))
    (hT_union : ∀ p, (⋃ j : Fin N, T p j) = pushSupp π (ηF p.1 p.2) (νF p.1) \ Z p.1) :
    ∃ (J : (C(K, ℂ) →L[ℂ] ℂ) →L[ℂ] (Fin N → (C(Y, ℂ) →L[ℂ] ℂ)))
      (P : (Fin N → (C(Y, ℂ) →L[ℂ] ℂ)) →L[ℂ] (C(K, ℂ) →L[ℂ] ℂ)),
      (∀ Λ, P (J Λ) = Λ) ∧
      (∀ Λ j, ‖J Λ j‖ ≤ ‖Λ‖) ∧
      (∀ w, ‖P w‖ ≤ (N : ℝ) * ‖w‖) ∧
      (∀ Λ (f : C(Y, ℂ)) j, J (mulRight Λ (f.comp π)) j = mulRight (J Λ j) f) ∧
      (∀ w (f : C(Y, ℂ)), P (fun j => mulRight (w j) f) = mulRight (P w) (f.comp π)) := by
  classical
  let Idx := Σ i : ℐ, 𝒥 i
  let Jterm : Idx → Fin N → (C(K, ℂ) →L[ℂ] ℂ) →L[ℂ] (C(Y, ℂ) →L[ℂ] ℂ) := fun p j =>
    (ofDensity (νF p.1)).comp ((indicatorLp (hTm p j)).comp
      ((toY (hp_ac p.1 p.2) (hp_univ p.1 p.2)).toContinuousLinearMap.comp (comp (ηF p.1 p.2))))
  have hJterm_norm : ∀ p j Λ, ‖Jterm p j Λ‖ ≤ ‖comp (ηF p.1 p.2) Λ‖ := fun p j Λ => by
    dsimp only [Jterm, ContinuousLinearMap.comp_apply]
    rw [norm_ofDensity]
    calc ‖indicatorLp (hTm p j) (toY (hp_ac p.1 p.2) (hp_univ p.1 p.2) (comp (ηF p.1 p.2) Λ))‖
        ≤ ‖toY (hp_ac p.1 p.2) (hp_univ p.1 p.2) (comp (ηF p.1 p.2) Λ)‖ := norm_indicatorLp_le _ _
      _ = ‖comp (ηF p.1 p.2) Λ‖ := (toY (hp_ac p.1 p.2) (hp_univ p.1 p.2)).norm_map _
  have hJ_summable_norm : ∀ Λ j, Summable fun p : Idx => ‖Jterm p j Λ‖ := fun Λ j =>
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => hJterm_norm p j Λ)
      (summable_norm_comp (fun p : Idx => ηF p.1 p.2) hIdx_pair Λ)
  have hJ_summable : ∀ Λ j, Summable fun p : Idx => Jterm p j Λ := fun Λ j =>
    Summable.of_norm (hJ_summable_norm Λ j)
  let Jfun : (C(K, ℂ) →L[ℂ] ℂ) → (Fin N → (C(Y, ℂ) →L[ℂ] ℂ)) := fun Λ j => ∑' p : Idx, Jterm p j Λ
  have hJ_norm_j : ∀ Λ j, ‖Jfun Λ j‖ ≤ ‖Λ‖ := fun Λ j => by
    calc ‖∑' p : Idx, Jterm p j Λ‖
        ≤ ∑' p : Idx, ‖Jterm p j Λ‖ := norm_tsum_le_tsum_norm (hJ_summable_norm Λ j)
      _ ≤ ∑' p : Idx, ‖comp (ηF p.1 p.2) Λ‖ :=
          (hJ_summable_norm Λ j).tsum_le_tsum (fun p => hJterm_norm p j Λ)
            (summable_norm_comp (fun p : Idx => ηF p.1 p.2) hIdx_pair Λ)
      _ ≤ ‖Λ‖ := tsum_norm_comp_le (fun p : Idx => ηF p.1 p.2) hIdx_pair Λ
  let J : (C(K, ℂ) →L[ℂ] ℂ) →L[ℂ] (Fin N → (C(Y, ℂ) →L[ℂ] ℂ)) :=
    LinearMap.mkContinuous
      { toFun := Jfun
        map_add' := fun Λ₁ Λ₂ => by
          ext j g
          dsimp only [Jfun, Pi.add_apply]
          have heq : (fun p : Idx => Jterm p j (Λ₁ + Λ₂)) =
              fun p : Idx => Jterm p j Λ₁ + Jterm p j Λ₂ := funext fun p => map_add _ _ _
          rw [heq, (hJ_summable Λ₁ j).tsum_add (hJ_summable Λ₂ j)]
        map_smul' := fun c Λ => by
          ext j g
          dsimp only [Jfun, RingHom.id_apply, Pi.smul_apply]
          have heq : (fun p : Idx => Jterm p j (c • Λ)) =
              fun p : Idx => c • Jterm p j Λ := funext fun p => map_smul _ _ _
          rw [heq, tsum_const_smul'' c] }
      1 fun Λ => by
        rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg Λ)]
        exact hJ_norm_j Λ
  let Pterm : Idx → (Fin N → (C(Y, ℂ) →L[ℂ] ℂ)) →L[ℂ] (C(K, ℂ) →L[ℂ] ℂ) := fun p =>
    (ofDensity (ηF p.1 p.2)).comp (∑ j : Fin N,
      (ofY (hp_ac p.1 p.2) (hp_univ p.1 p.2)).comp ((indicatorLp (hTm p j)).comp
        ((comp (νF p.1)).comp (ContinuousLinearMap.proj j))))
  have hPterm_apply : ∀ p w, Pterm p w =
      ofDensity (ηF p.1 p.2) (∑ j : Fin N,
        ofY (hp_ac p.1 p.2) (hp_univ p.1 p.2) (indicatorLp (hTm p j) (comp (νF p.1) (w j)))) := fun p w => by
    dsimp only [Pterm]
    simp only [ContinuousLinearMap.comp_apply, FunLike.coe_sum, Finset.sum_apply,
      ContinuousLinearMap.proj_apply]
  have hP_sum_le : ∀ (w : Fin N → (C(Y, ℂ) →L[ℂ] ℂ)) (F : Finset Idx),
      ∑ p ∈ F, ‖Pterm p w‖ ≤ (N : ℝ) * ‖w‖ := by
    intro w F
    have hstep1 : ∀ p ∈ F, ‖Pterm p w‖ ≤
        ∑ j : Fin N, ∫ y in T p j, ‖(comp (νF p.1) (w j) : Y → ℂ) y‖ ∂(νF p.1) := fun p _ => by
      rw [hPterm_apply, norm_ofDensity]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      calc ‖ofY (hp_ac p.1 p.2) (hp_univ p.1 p.2) (indicatorLp (hTm p j) (comp (νF p.1) (w j)))‖
          ≤ ‖indicatorLp (hTm p j) (comp (νF p.1) (w j))‖ := norm_ofY_le _ _ _
        _ = ∫ y in T p j, ‖(comp (νF p.1) (w j) : Y → ℂ) y‖ ∂(νF p.1) := norm_indicatorLp_eq _ _
    have hstep2 : ∀ j : Fin N,
        ∑ p ∈ F, ∫ y in T p j, ‖(comp (νF p.1) (w j) : Y → ℂ) y‖ ∂(νF p.1) ≤ ‖w j‖ := by
      intro j
      let Sν : Finset ℐ := F.image Sigma.fst
      have hgroup : ∑ p ∈ F, ∫ y in T p j, ‖(comp (νF p.1) (w j) : Y → ℂ) y‖ ∂(νF p.1) =
          ∑ i ∈ Sν, ∑ p ∈ F.filter (fun p => p.1 = i),
            ∫ y in T p j, ‖(comp (νF p.1) (w j) : Y → ℂ) y‖ ∂(νF p.1) := by
        exact (Finset.sum_fiberwise_of_maps_to (fun p hp => Finset.mem_image_of_mem Sigma.fst hp) _).symm
      rw [hgroup]
      have hfiber : ∀ i ∈ Sν,
          ∑ p ∈ F.filter (fun p => p.1 = i),
            ∫ y in T p j, ‖(comp (νF p.1) (w j) : Y → ℂ) y‖ ∂(νF p.1) ≤ ‖comp (νF i) (w j)‖ := by
        intro i _
        let Gν := F.filter (fun p => p.1 = i)
        have heq_f : ∑ p ∈ Gν, ∫ y in T p j, ‖(comp (νF p.1) (w j) : Y → ℂ) y‖ ∂(νF p.1) =
            ∑ p ∈ Gν, ∫ y in T p j, ‖(comp (νF i) (w j) : Y → ℂ) y‖ ∂(νF i) := by
          refine Finset.sum_congr rfl fun p hp => ?_
          have hpν : p.1 = i := (Finset.mem_filter.mp hp).2
          cases hpν; rfl
        rw [heq_f]
        have hdisjG : (↑Gν : Set Idx).PairwiseDisjoint (fun p => T p j) := by
          rintro ⟨i₁, η₁⟩ h1 ⟨i₂, η₂⟩ h2 hne
          have h1i : i₁ = i := (Finset.mem_filter.mp h1).2
          have h2i : i₂ = i := (Finset.mem_filter.mp h2).2
          subst i₁; subst i₂
          exact hT_disj_η i j η₁ η₂ (fun h => hne (by subst h; rfl))
        rw [← integral_biUnion_finset Gν (fun p _ => hTm p j) hdisjG
          (fun p _ => (L1.integrable_coeFn (comp (νF i) (w j))).norm.integrableOn),
          L1.norm_eq_integral_norm]
        exact setIntegral_le_integral (L1.integrable_coeFn (comp (νF i) (w j))).norm
          (Filter.Eventually.of_forall fun _ => norm_nonneg _)
      calc ∑ i ∈ Sν, ∑ p ∈ F.filter (fun p => p.1 = i),
            ∫ y in T p j, ‖(comp (νF p.1) (w j) : Y → ℂ) y‖ ∂(νF p.1)
          ≤ ∑ i ∈ Sν, ‖comp (νF i) (w j)‖ := Finset.sum_le_sum hfiber
        _ ≤ ‖w j‖ := sum_norm_comp_le νF hℐ_pair (w j) Sν
    calc ∑ p ∈ F, ‖Pterm p w‖
        ≤ ∑ p ∈ F, ∑ j : Fin N, ∫ y in T p j, ‖(comp (νF p.1) (w j) : Y → ℂ) y‖ ∂(νF p.1) :=
          Finset.sum_le_sum hstep1
      _ = ∑ j : Fin N, ∑ p ∈ F, ∫ y in T p j, ‖(comp (νF p.1) (w j) : Y → ℂ) y‖ ∂(νF p.1) :=
          Finset.sum_comm
      _ ≤ ∑ j : Fin N, ‖w j‖ := Finset.sum_le_sum fun j _ => hstep2 j
      _ ≤ ∑ _ : Fin N, ‖w‖ := Finset.sum_le_sum fun j _ => norm_le_pi_norm w j
      _ = (N : ℝ) * ‖w‖ := by simp
  have hP_summable_norm : ∀ w, Summable fun p : Idx => ‖Pterm p w‖ := fun w =>
    summable_of_sum_le (fun _ => norm_nonneg _) (hP_sum_le w)
  have hP_summable : ∀ w, Summable fun p : Idx => Pterm p w := fun w =>
    Summable.of_norm (hP_summable_norm w)
  let Pfun : (Fin N → (C(Y, ℂ) →L[ℂ] ℂ)) → (C(K, ℂ) →L[ℂ] ℂ) := fun w => ∑' p : Idx, Pterm p w
  have hP_norm : ∀ w, ‖Pfun w‖ ≤ (N : ℝ) * ‖w‖ := fun w =>
    (norm_tsum_le_tsum_norm (hP_summable_norm w)).trans
      ((hP_summable_norm w).tsum_le_of_sum_le (hP_sum_le w))
  let P : (Fin N → (C(Y, ℂ) →L[ℂ] ℂ)) →L[ℂ] (C(K, ℂ) →L[ℂ] ℂ) :=
    LinearMap.mkContinuous
      { toFun := Pfun
        map_add' := fun w₁ w₂ => by
          dsimp only [Pfun]
          have heq : (fun p : Idx => Pterm p (w₁ + w₂)) =
              fun p : Idx => Pterm p w₁ + Pterm p w₂ := funext fun p => map_add _ _ _
          rw [heq, (hP_summable w₁).tsum_add (hP_summable w₂)]
        map_smul' := fun c w => by
          dsimp only [Pfun, RingHom.id_apply]
          have heq : (fun p : Idx => Pterm p (c • w)) =
              fun p : Idx => c • Pterm p w := funext fun p => map_smul _ _ _
          rw [heq, tsum_const_smul'' c] }
      (N : ℝ) hP_norm
  have hPJ : ∀ Λ, P (J Λ) = Λ := by
    intro Λ
    have hcomp_J : ∀ (p₀ : Idx) (j : Fin N),
        indicatorLp (hTm p₀ j) (comp (νF p₀.1) (J Λ j)) =
          indicatorLp (hTm p₀ j) (toY (hp_ac p₀.1 p₀.2) (hp_univ p₀.1 p₀.2) (comp (ηF p₀.1 p₀.2) Λ)) := by
      intro p₀ j
      let L : (C(Y, ℂ) →L[ℂ] ℂ) →L[ℂ] Lp ℂ 1 (νF p₀.1) :=
        (indicatorLp (hTm p₀ j)).comp (comp (νF p₀.1))
      have h1 : L (J Λ j) = ∑' p : Idx, L (Jterm p j Λ) := L.map_tsum (hJ_summable Λ j)
      change L (J Λ j) = _
      rw [h1, tsum_eq_single p₀]
      · dsimp only [L, Jterm, ContinuousLinearMap.comp_apply]
        rw [comp_ofDensity_self, indicatorLp_indicatorLp_self]
        rfl
      · intro p hp
        dsimp only [L, Jterm, ContinuousLinearMap.comp_apply]
        by_cases hν : p.1 = p₀.1
        · rcases p with ⟨i, η⟩
          rcases p₀ with ⟨i₀, η₀⟩
          dsimp only at hν
          subst hν
          have hη : η ≠ η₀ := fun h => hp (by subst h; rfl)
          rw [comp_ofDensity_self]
          exact indicatorLp_indicatorLp_of_disjoint (hTm ⟨i, η₀⟩ j) (hTm ⟨i, η⟩ j)
            (hT_disj_η i j η₀ η hη.symm) _
        · rw [comp_ofDensity_of_mutuallySingular _ (hℐ_pair hν), map_zero]
    have hPterm_J : ∀ p : Idx, Pterm p (J Λ) = ofDensity (ηF p.1 p.2) (comp (ηF p.1 p.2) Λ) := by
      intro p
      rw [hPterm_apply]
      congr 1
      have hsum_eq : (∑ j : Fin N, ofY (hp_ac p.1 p.2) (hp_univ p.1 p.2)
            (indicatorLp (hTm p j) (comp (νF p.1) (J Λ j)))) =
          ofY (hp_ac p.1 p.2) (hp_univ p.1 p.2)
            (∑ j : Fin N, indicatorLp (hTm p j) (toY (hp_ac p.1 p.2) (hp_univ p.1 p.2) (comp (ηF p.1 p.2) Λ))) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hcomp_J p j]
      rw [hsum_eq, sum_indicatorLp_fin (hTm p) (hT_disj_j p)]
      have hsupp : ∀ᵐ y ∂(νF p.1), y ∉ (⋃ j : Fin N, T p j) →
          (toY (hp_ac p.1 p.2) (hp_univ p.1 p.2) (comp (ηF p.1 p.2) Λ) : Y → ℂ) y = 0 := by
        rw [hT_union p]
        have hnotZ : ∀ᵐ y ∂(νF p.1), y ∉ Z p.1 := by
          rw [MeasureTheory.ae_iff]; simpa using hZ0 p.1
        filter_upwards [toY_ae_support (hp_ac p.1 p.2) (hp_univ p.1 p.2) (comp (ηF p.1 p.2) Λ), hnotZ]
          with y hsup hyZ hnot
        refine hsup fun hyS => hnot ⟨hyS, hyZ⟩
      rw [indicatorLp_eq_self_of_ae_support (MeasurableSet.iUnion (hTm p)) hsupp, ofY_toY]
    change ∑' p : Idx, Pterm p (J Λ) = Λ
    simp_rw [hPterm_J]
    exact tsum_ofDensity_comp_eq_of_maximal (fun p : Idx => ηF p.1 p.2) hIdx_pair hIdx_max Λ
  have hJ_equiv : ∀ Λ (f : C(Y, ℂ)) j, J (mulRight Λ (f.comp π)) j = mulRight (J Λ j) f := by
    intro Λ f j
    let mulY : (C(Y, ℂ) →L[ℂ] ℂ) →L[ℂ] (C(Y, ℂ) →L[ℂ] ℂ) :=
      LinearMap.mkContinuous
        { toFun := fun w => mulRight w f
          map_add' := fun w₁ w₂ => by ext g; simp
          map_smul' := fun c w => by ext g; simp }
        ‖f‖ fun w => ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g => by
          change ‖w (f * g)‖ ≤ ‖f‖ * ‖w‖ * ‖g‖
          calc ‖w (f * g)‖ ≤ ‖w‖ * ‖f * g‖ := w.le_opNorm _
            _ ≤ ‖w‖ * (‖f‖ * ‖g‖) := mul_le_mul_of_nonneg_left (norm_mul_le f g) (norm_nonneg w)
            _ = ‖f‖ * ‖w‖ * ‖g‖ := by ring
    change ∑' p : Idx, Jterm p j (mulRight Λ (f.comp π)) = mulY (∑' p : Idx, Jterm p j Λ)
    rw [mulY.map_tsum (hJ_summable Λ j)]
    refine tsum_congr fun p => ?_
    dsimp only [Jterm, mulY, ContinuousLinearMap.comp_apply, LinearMap.mkContinuous_apply,
      LinearMap.coe_mk, AddHom.coe_mk]
    change ofDensity (νF p.1) (indicatorLp (hTm p j) (toY (hp_ac p.1 p.2) (hp_univ p.1 p.2)
        (comp (ηF p.1 p.2) (mulRight Λ (f.comp π))))) =
      mulRight (ofDensity (νF p.1) (indicatorLp (hTm p j) (toY (hp_ac p.1 p.2) (hp_univ p.1 p.2)
        (comp (ηF p.1 p.2) Λ)))) f
    rw [comp_mulRight, toY_smulLp, indicatorLp_smulLp, ofDensity_smulLp]
  have hP_equiv : ∀ w (f : C(Y, ℂ)),
      P (fun j => mulRight (w j) f) = mulRight (P w) (f.comp π) := by
    intro w f
    let mulK : (C(K, ℂ) →L[ℂ] ℂ) →L[ℂ] (C(K, ℂ) →L[ℂ] ℂ) :=
      LinearMap.mkContinuous
        { toFun := fun Λ => mulRight Λ (f.comp π)
          map_add' := fun Λ₁ Λ₂ => by ext g; simp
          map_smul' := fun c Λ => by ext g; simp }
        ‖f.comp π‖ fun Λ => ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g => by
          change ‖Λ (f.comp π * g)‖ ≤ ‖f.comp π‖ * ‖Λ‖ * ‖g‖
          calc ‖Λ (f.comp π * g)‖ ≤ ‖Λ‖ * ‖f.comp π * g‖ := Λ.le_opNorm _
            _ ≤ ‖Λ‖ * (‖f.comp π‖ * ‖g‖) :=
                mul_le_mul_of_nonneg_left (norm_mul_le _ g) (norm_nonneg Λ)
            _ = ‖f.comp π‖ * ‖Λ‖ * ‖g‖ := by ring
    change ∑' p : Idx, Pterm p (fun j => mulRight (w j) f) = mulK (∑' p : Idx, Pterm p w)
    rw [mulK.map_tsum (hP_summable w)]
    refine tsum_congr fun p => ?_
    rw [hPterm_apply, hPterm_apply]
    change ofDensity (ηF p.1 p.2) (∑ j : Fin N,
        ofY (hp_ac p.1 p.2) (hp_univ p.1 p.2) (indicatorLp (hTm p j) (comp (νF p.1) (mulRight (w j) f)))) =
      mulRight (ofDensity (ηF p.1 p.2) (∑ j : Fin N,
        ofY (hp_ac p.1 p.2) (hp_univ p.1 p.2) (indicatorLp (hTm p j) (comp (νF p.1) (w j))))) (f.comp π)
    rw [← ofDensity_smulLp]
    congr 1
    have hsmul_sum : ∀ (u : Fin N → Lp ℂ 1 (ηF p.1 p.2)),
        smulLp (f.comp π) (∑ j : Fin N, u j) = ∑ j : Fin N, smulLp (f.comp π) (u j) := fun u => by
      apply Lp.ext_iff.mpr
      have hall : ∀ᵐ x ∂(ηF p.1 p.2), ∀ j : Fin N,
          (smulLp (f.comp π) (u j) : K → ℂ) x = (f.comp π) x * (u j : K → ℂ) x :=
        ae_all_iff.mpr fun j => coeFn_smulLp (f.comp π) (u j)
      filter_upwards [coeFn_smulLp (f.comp π) (∑ j : Fin N, u j),
        coeFn_finset_sum_L1 Finset.univ u,
        coeFn_finset_sum_L1 Finset.univ (fun j => smulLp (f.comp π) (u j)), hall]
        with x h1 h2 h3 h4
      rw [h1, h2, h3, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => (h4 j).symm
    rw [hsmul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [comp_mulRight, indicatorLp_smulLp, ofY_smulLp]
  exact ⟨J, P, hPJ, hJ_norm_j, hP_norm, hJ_equiv, hP_equiv⟩

/-- Given a continuous map `π : C(K, Y)` between compact Hausdorff spaces with fibers of size `≤ N`,
there exist `C(Y, ℂ)`-equivariant continuous linear maps
`J : (C(K, ℂ) →L[ℂ] ℂ) →L[ℂ] (Fin N → (C(Y, ℂ) →L[ℂ] ℂ))` and
`P : (Fin N → (C(Y, ℂ) →L[ℂ] ℂ)) →L[ℂ] (C(K, ℂ) →L[ℂ] ℂ)`
with `P (J Λ) = Λ`, `‖J Λ j‖ ≤ ‖Λ‖`, and `‖P w‖ ≤ N * ‖w‖`. -/
theorem exists_dual_retraction_of_fiber_bound (π : C(K, Y)) {N : ℕ}
    (hfib : ∀ (y : Y) (x : Fin (N + 1) → K), Function.Injective x → (∀ i, π (x i) = y) → False) :
    ∃ (J : (C(K, ℂ) →L[ℂ] ℂ) →L[ℂ] (Fin N → (C(Y, ℂ) →L[ℂ] ℂ)))
      (P : (Fin N → (C(Y, ℂ) →L[ℂ] ℂ)) →L[ℂ] (C(K, ℂ) →L[ℂ] ℂ)),
      (∀ Λ, P (J Λ) = Λ) ∧
      (∀ Λ j, ‖J Λ j‖ ≤ ‖Λ‖) ∧
      (∀ w, ‖P w‖ ≤ (N : ℝ) * ‖w‖) ∧
      (∀ Λ (f : C(Y, ℂ)) j, J (mulRight Λ (f.comp π)) j = mulRight (J Λ j) f) ∧
      (∀ w (f : C(Y, ℂ)), P (fun j => mulRight (w j) f) = mulRight (P w) (f.comp π)) := by
  classical
  obtain ⟨ℐ, hℐ_prop, hℐ_pair, hℐ_max⟩ := exists_maximal_prob_family_Y (Y := Y)
  have : ∀ ν : ℐ, ν.val.Regular := fun ν => (hℐ_prop ν.val ν.prop).1
  have : ∀ ν : ℐ, IsProbabilityMeasure ν.val := fun ν => (hℐ_prop ν.val ν.prop).2
  have : ∀ ν : ℐ, IsFiniteMeasure ν.val := fun _ => inferInstance
  have hℐ_pair' : Pairwise fun ν₁ ν₂ : ℐ => ν₁.val ⟂ₘ ν₂.val :=
    fun ν₁ ν₂ hne => hℐ_pair ν₁.prop ν₂.prop (Subtype.coe_ne_coe.mpr hne)
  have h𝒥_ex : ∀ ν : ℐ, ∃ 𝒥 : Set (Measure K),
      (∀ η ∈ 𝒥, η.Regular ∧ IsProbabilityMeasure η ∧ η.map π ≪ ν.val ∧ IsPiUnivalent π η) ∧
      𝒥.Pairwise (· ⟂ₘ ·) ∧
      ∀ ρ : Measure K, ρ.Regular → IsFiniteMeasure ρ → ρ.map π ≪ ν.val →
        (∀ η ∈ 𝒥, ρ ⟂ₘ η) → ρ = 0 := fun ν =>
    exists_maximal_piUnivalent_family hfib ν.val
  choose 𝒥 h𝒥_prop h𝒥_pair h𝒥_max using h𝒥_ex
  let Idx := Σ ν : ℐ, (𝒥 ν)
  have : ∀ (ν : ℐ) (η : 𝒥 ν), η.val.Regular := fun ν η => (h𝒥_prop ν η.val η.prop).1
  have : ∀ (ν : ℐ) (η : 𝒥 ν), IsProbabilityMeasure η.val := fun ν η => (h𝒥_prop ν η.val η.prop).2.1
  have : ∀ (ν : ℐ) (η : 𝒥 ν), IsFiniteMeasure η.val := fun _ _ => inferInstance
  have hp_ac : ∀ (ν : ℐ) (η : 𝒥 ν), η.val.map π ≪ ν.val := fun ν η => (h𝒥_prop ν η.val η.prop).2.2.1
  have hp_univ : ∀ (ν : ℐ) (η : 𝒥 ν), IsPiUnivalent π η.val := fun ν η => (h𝒥_prop ν η.val η.prop).2.2.2
  have hIdx_pair : Pairwise fun p₁ p₂ : Idx => p₁.2.val ⟂ₘ p₂.2.val := by
    rintro ⟨ν₁, η₁⟩ ⟨ν₂, η₂⟩ hne
    by_cases hν : ν₁ = ν₂
    · subst hν
      have hη : η₁ ≠ η₂ := fun h => hne (by subst h; rfl)
      exact h𝒥_pair ν₁ η₁.prop η₂.prop (Subtype.coe_ne_coe.mpr hη)
    · have hms := hℐ_pair' hν
      refine ⟨π ⁻¹' hms.nullSet, π.continuous.measurable hms.measurableSet_nullSet, ?_, ?_⟩
      · have h1 := (hp_ac ν₁ η₁) hms.measure_nullSet
        rwa [Measure.map_apply π.continuous.measurable hms.measurableSet_nullSet] at h1
      · have h2 := (hp_ac ν₂ η₂) hms.measure_compl_nullSet
        rw [Measure.map_apply π.continuous.measurable hms.measurableSet_nullSet.compl] at h2
        simpa [Set.preimage_compl] using h2
  have hIdx_max : ∀ ρ : Measure K, ρ.Regular → IsFiniteMeasure ρ →
      (∀ p : Idx, ρ ⟂ₘ p.2.val) → ρ = 0 := by
    intro ρ hρ_reg hρ_fin hρ_sing
    by_contra hρ0
    let ρY : Measure Y := ρ.map π
    have hρY_reg : ρY.Regular := regular_map_of_continuous π.continuous
    have hρY_fin : IsFiniteMeasure ρY := Measure.isFiniteMeasure_map ρ π
    have hρY0 : ρY ≠ 0 := fun h0 => hρ0 <| by
      have h1 : ρY Set.univ = 0 := by simp [h0]
      rw [Measure.map_apply π.continuous.measurable MeasurableSet.univ, Set.preimage_univ,
        Measure.measure_univ_eq_zero] at h1
      exact h1
    have hnotall : ¬ ∀ ν ∈ ℐ, ρY ⟂ₘ ν := fun hall => hρY0 (hℐ_max ρY hρY_reg hρY_fin hall)
    push Not at hnotall
    obtain ⟨ν₀, hν₀_mem, hnot_ms⟩ := hnotall
    let ν : ℐ := ⟨ν₀, hν₀_mem⟩
    let hsing := Measure.mutuallySingular_singularPart ρY ν.val
    let t : Set Y := hsing.nullSet
    have htm : MeasurableSet t := hsing.measurableSet_nullSet
    let ρ' : Measure K := ρ.restrict (π ⁻¹' t)
    have hρ'_reg : ρ'.Regular := Measure.Regular.restrict_of_measure_ne_top (measure_ne_top _ _)
    have hρ'_fin : IsFiniteMeasure ρ' := isFiniteMeasure_of_le ρ Measure.restrict_le_self
    have hρ'_map : ρ'.map π = ρY.restrict t := by
      ext A hAm
      rw [Measure.map_apply π.continuous.measurable hAm,
        Measure.restrict_apply (π.continuous.measurable hAm),
        Measure.restrict_apply hAm, Measure.map_apply π.continuous.measurable (hAm.inter htm),
        Set.preimage_inter]
    have hρ'_ac : ρ'.map π ≪ ν.val := by
      rw [hρ'_map]
      have hdecomp := Measure.haveLebesgueDecomposition_add ρY ν.val
      have hrt : ρY.restrict t = (ν.val.withDensity (ρY.rnDeriv ν.val)).restrict t := by
        conv_lhs => rw [hdecomp]
        rw [Measure.restrict_add, hsing.restrict_nullSet, zero_add]
      rw [hrt]
      exact Measure.restrict_le_self.absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _)
    have hρ'_sing : ∀ η ∈ 𝒥 ν, ρ' ⟂ₘ η := fun η hη =>
      (hρ_sing ⟨ν, ⟨η, hη⟩⟩).mono Measure.restrict_le_self le_rfl
    have hρ'0 : ρ' = 0 := h𝒥_max ν ρ' hρ'_reg hρ'_fin hρ'_ac hρ'_sing
    have hwd0 : ν.val.withDensity (ρY.rnDeriv ν.val) = 0 := by
      have h1 : (ν.val.withDensity (ρY.rnDeriv ν.val)).restrict t = 0 := by
        have hdecomp := Measure.haveLebesgueDecomposition_add ρY ν.val
        have hrt : ρY.restrict t = (ν.val.withDensity (ρY.rnDeriv ν.val)).restrict t := by
          conv_lhs => rw [hdecomp]
          rw [Measure.restrict_add, hsing.restrict_nullSet, zero_add]
        rw [← hrt, ← hρ'_map, hρ'0, Measure.map_zero]
      have h2 : (ν.val.withDensity (ρY.rnDeriv ν.val)) tᶜ = 0 :=
        withDensity_absolutelyContinuous _ _ hsing.measure_compl_nullSet
      rw [← Measure.measure_univ_eq_zero]
      have hcov : Set.univ ⊆ t ∪ tᶜ := fun y _ => by
        by_cases hy : y ∈ t; exact Or.inl hy; exact Or.inr hy
      refine le_antisymm ?_ zero_le
      calc (ν.val.withDensity (ρY.rnDeriv ν.val)) Set.univ
          ≤ (ν.val.withDensity (ρY.rnDeriv ν.val)) (t ∪ tᶜ) := measure_mono hcov
        _ ≤ (ν.val.withDensity (ρY.rnDeriv ν.val)) t + (ν.val.withDensity (ρY.rnDeriv ν.val)) tᶜ :=
            measure_union_le _ _
        _ = 0 := by
            have ht0 : (ν.val.withDensity (ρY.rnDeriv ν.val)) t = 0 := by
              rw [← Measure.restrict_apply_univ, h1]; simp
            rw [ht0, h2, add_zero]
    have hms_contra : ρY ⟂ₘ ν.val := by
      have hdecomp := Measure.haveLebesgueDecomposition_add ρY ν.val
      rw [hwd0, add_zero] at hdecomp
      rw [hdecomp]
      exact Measure.mutuallySingular_singularPart ρY ν.val
    exact hnot_ms hms_contra
  have h𝒥_cnt : ∀ ν : ℐ, Countable (𝒥 ν) := fun ν => by
    have hcnt := countable_of_fiber_bound hfib
      (fun η hη => ⟨(h𝒥_prop ν η hη).1, (h𝒥_prop ν η hη).2.1, (h𝒥_prop ν η hη).2.2.1⟩)
      (h𝒥_pair ν)
    exact hcnt.to_subtype
  have hidx_ex : ∀ ν : ℐ, ∃ f : 𝒥 ν → ℕ, Function.Injective f := fun ν => by
    have : Countable (𝒥 ν) := h𝒥_cnt ν
    exact exists_injective_nat (𝒥 ν)
  choose idx hidx_inj using hidx_ex
  let Z : ℐ → Set Y := fun ν =>
    ⋃ (t : Fin (N + 1) → 𝒥 ν) (_ : Function.Injective t),
      ⋂ i : Fin (N + 1), pushSupp π (t i).val ν.val
  have hZm : ∀ ν : ℐ, MeasurableSet (Z ν) := fun ν => by
    have : Countable (𝒥 ν) := h𝒥_cnt ν
    refine MeasurableSet.iUnion fun t => MeasurableSet.iUnion fun _ => ?_
    exact MeasurableSet.iInter fun i => measurableSet_pushSupp π (t i).val ν.val
  have hZ0 : ∀ ν : ℐ, ν.val (Z ν) = 0 := fun ν => by
    have : Countable (𝒥 ν) := h𝒥_cnt ν
    refine measure_iUnion_null fun t => ?_
    by_cases ht : Function.Injective t
    · have heq_u : (⋃ (_ : Function.Injective t), ⋂ i : Fin (N + 1), pushSupp π (t i).val ν.val) =
          ⋂ i : Fin (N + 1), pushSupp π (t i).val ν.val := by
        ext y; simp [ht]
      rw [heq_u]
      let σ : Fin (N + 1) → Measure K := fun i => (t i).val
      have : ∀ i, (σ i).Regular := fun i => (h𝒥_prop ν (t i).val (t i).prop).1
      have : ∀ i, IsFiniteMeasure (σ i) := fun i => by
        have := (h𝒥_prop ν (t i).val (t i).prop).2.1; infer_instance
      have hσ_pair : Pairwise fun i j => σ i ⟂ₘ σ j := fun i j hij =>
        h𝒥_pair ν (t i).prop (t j).prop (Subtype.coe_ne_coe.mpr (ht.ne hij))
      have hσ_ac : ∀ i, (σ i).map π ≪ ν.val := fun i => (h𝒥_prop ν (t i).val (t i).prop).2.2.1
      exact overlap_le_N hfib σ hσ_pair hσ_ac
    · simp [ht]
  let prev : ∀ (ν : ℐ), 𝒥 ν → Finset (𝒥 ν) := fun ν η =>
    (Finset.range (idx ν η)).preimage (idx ν) ((hidx_inj ν).injOn)
  have hmem_prev : ∀ (ν : ℐ) (η β : 𝒥 ν), β ∈ prev ν η ↔ idx ν β < idx ν η := fun ν η β => by
    simp [prev]
  let T : Idx → Fin N → Set Y := fun p j =>
    { y : Y | y ∈ pushSupp π p.2.val p.1.val \ Z p.1 ∧
      ((prev p.1 p.2).filter fun β => y ∈ pushSupp π β.val p.1.val).card = j.val }
  have hTm : ∀ p j, MeasurableSet (T p j) := fun p j => by
    have heq : { y : Y | ((prev p.1 p.2).filter fun β => y ∈ pushSupp π β.val p.1.val).card = j.val } =
        ⋃ G ∈ (prev p.1 p.2).powersetCard j.val,
          (⋂ β ∈ G, pushSupp π β.val p.1.val) ∩
            (⋂ β ∈ prev p.1 p.2 \ G, (pushSupp π β.val p.1.val)ᶜ) := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_powersetCard, Set.mem_inter_iff,
        Set.mem_iInter, Set.mem_compl_iff]
      constructor
      · intro hcard
        refine ⟨(prev p.1 p.2).filter fun β => y ∈ pushSupp π β.val p.1.val,
          ⟨Finset.filter_subset _ _, hcard⟩,
          fun β hβ => (Finset.mem_filter.mp hβ).2,
          fun β hβ hmem => (Finset.mem_sdiff.mp hβ).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hβ).1, hmem⟩)⟩
      · rintro ⟨G, ⟨hGsub, hGcard⟩, hGin, hGout⟩
        have hfeq : (prev p.1 p.2).filter (fun β => y ∈ pushSupp π β.val p.1.val) = G := by
          ext β
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨hβp, hβy⟩
            by_contra hnotG
            exact hGout β (Finset.mem_sdiff.mpr ⟨hβp, hnotG⟩) hβy
          · intro hβG
            exact ⟨hGsub hβG, hGin β hβG⟩
        rw [hfeq, hGcard]
    have hm1 : MeasurableSet (pushSupp π p.2.val p.1.val \ Z p.1) :=
      (measurableSet_pushSupp π p.2.val p.1.val).diff (hZm p.1)
    have hm2 : MeasurableSet { y : Y | ((prev p.1 p.2).filter fun β => y ∈ pushSupp π β.val p.1.val).card = j.val } := by
      rw [heq]
      refine MeasurableSet.biUnion ((prev p.1 p.2).powersetCard j.val).countable_toSet fun G _ => ?_
      exact (MeasurableSet.biInter G.countable_toSet fun β _ => measurableSet_pushSupp π β.val p.1.val).inter
        (MeasurableSet.biInter (prev p.1 p.2 \ G).countable_toSet fun β _ => (measurableSet_pushSupp π β.val p.1.val).compl)
    exact hm1.inter hm2
  have hT_disj_η : ∀ (ν : ℐ) (j : Fin N) (η₁ η₂ : 𝒥 ν), η₁ ≠ η₂ →
      Disjoint (T ⟨ν, η₁⟩ j) (T ⟨ν, η₂⟩ j) := by
    intro ν j η₁ η₂ hne
    rw [Set.disjoint_left]
    intro y hy₁ hy₂
    have hne_idx : idx ν η₁ ≠ idx ν η₂ := (hidx_inj ν).ne hne
    rcases lt_or_gt_of_ne hne_idx with hlt | hlt
    · have hssub : ((prev ν η₁).filter fun β => y ∈ pushSupp π β.val ν.val) ⊂
          ((prev ν η₂).filter fun β => y ∈ pushSupp π β.val ν.val) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun β hβ => ?_, fun heq => ?_⟩
        · rcases Finset.mem_filter.mp hβ with ⟨hβ1, hβy⟩
          exact Finset.mem_filter.mpr ⟨(hmem_prev ν η₂ β).mpr (((hmem_prev ν η₁ β).mp hβ1).trans hlt), hβy⟩
        · have hmem2 : η₁ ∈ (prev ν η₂).filter fun β => y ∈ pushSupp π β.val ν.val :=
            Finset.mem_filter.mpr ⟨(hmem_prev ν η₂ η₁).mpr hlt, hy₁.1.1⟩
          rw [← heq] at hmem2
          have := (hmem_prev ν η₁ η₁).mp (Finset.mem_filter.mp hmem2).1
          exact lt_irrefl _ this
      have hcard_lt := Finset.card_lt_card hssub
      rw [hy₁.2, hy₂.2] at hcard_lt
      exact lt_irrefl _ hcard_lt
    · have hssub : ((prev ν η₂).filter fun β => y ∈ pushSupp π β.val ν.val) ⊂
          ((prev ν η₁).filter fun β => y ∈ pushSupp π β.val ν.val) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun β hβ => ?_, fun heq => ?_⟩
        · rcases Finset.mem_filter.mp hβ with ⟨hβ2, hβy⟩
          exact Finset.mem_filter.mpr ⟨(hmem_prev ν η₁ β).mpr (((hmem_prev ν η₂ β).mp hβ2).trans hlt), hβy⟩
        · have hmem1 : η₂ ∈ (prev ν η₁).filter fun β => y ∈ pushSupp π β.val ν.val :=
            Finset.mem_filter.mpr ⟨(hmem_prev ν η₁ η₂).mpr hlt, hy₂.1.1⟩
          rw [← heq] at hmem1
          have := (hmem_prev ν η₂ η₂).mp (Finset.mem_filter.mp hmem1).1
          exact lt_irrefl _ this
      have hcard_lt := Finset.card_lt_card hssub
      rw [hy₁.2, hy₂.2] at hcard_lt
      exact lt_irrefl _ hcard_lt
  have hT_disj_j : ∀ p : Idx, Pairwise fun j₁ j₂ : Fin N => Disjoint (T p j₁) (T p j₂) := by
    intro p j₁ j₂ hne
    rw [Set.disjoint_left]
    intro y hy₁ hy₂
    exact hne (Fin.ext (hy₁.2.symm.trans hy₂.2))
  have hT_union : ∀ p : Idx, (⋃ j : Fin N, T p j) = pushSupp π p.2.val p.1.val \ Z p.1 := by
    intro p
    ext y
    simp only [Set.mem_iUnion, T, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, hy, _⟩; exact hy
    · intro hy
      let F : Finset (𝒥 p.1) := (prev p.1 p.2).filter fun β => y ∈ pushSupp π β.val p.1.val
      have hcard_lt : F.card < N := by
        by_contra hge
        push Not at hge
        have hnotmem : p.2 ∉ F := fun hm =>
          lt_irrefl _ ((hmem_prev p.1 p.2 p.2).mp (Finset.mem_filter.mp hm).1)
        have hcard_ins : N + 1 ≤ (insert p.2 F).card := by
          rw [Finset.card_insert_of_notMem hnotmem]; omega
        obtain ⟨G, hGsub, hGcard⟩ := Finset.exists_subset_card_eq hcard_ins
        let e : Fin (N + 1) ≃ G := (Finset.equivFinOfCardEq hGcard).symm
        let t : Fin (N + 1) → 𝒥 p.1 := fun i => (e i).val
        have ht_inj : Function.Injective t := fun i₁ i₂ heq =>
          e.injective (Subtype.ext heq)
        have hyZ : y ∈ Z p.1 := by
          refine Set.mem_iUnion.mpr ⟨t, Set.mem_iUnion.mpr ⟨ht_inj, Set.mem_iInter.mpr fun i => ?_⟩⟩
          have hmem := hGsub (e i).prop
          rcases Finset.mem_insert.mp hmem with heq | hF
          · dsimp only [t]; rw [heq]; exact hy.1
          · exact (Finset.mem_filter.mp hF).2
        exact hy.2 hyZ
      exact ⟨⟨F.card, hcard_lt⟩, hy, rfl⟩
  exact retraction_of_coloring π (fun ν : ℐ => ν.val) hℐ_pair' (fun _ η => η.val)
    hp_ac hp_univ hIdx_pair hIdx_max Z hZ0 T hTm hT_disj_η hT_disj_j hT_union

end RetractionConstruction

end DualRetractionAll

section ExtendOnePoint

open scoped Topology

variable {S : Type u} [TopologicalSpace S] [T2Space S]

lemma exists_approxUnit_elem [LocallyCompactSpace S] (L : TopologicalSpace.Compacts S) :
    ∃ e : C₀(S, ℂ), ‖e‖ ≤ 1 ∧ (∀ s ∈ L, e s = 1) ∧ ∀ s : S, ‖e s - 1‖ ≤ 1 := by
  obtain ⟨fR, hf1, hf_comp, _, hf01⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen L.isCompact isOpen_univ (Set.subset_univ _)
  let e : C₀(S, ℂ) :=
    ⟨⟨fun s => (fR s : ℂ), Complex.continuous_ofReal.comp fR.continuous⟩, by
      have h0 := (Complex.continuous_ofReal.tendsto 0).comp
        (tendsto_cocompact_of_compact_tsupport hf_comp)
      rw [Complex.ofReal_zero] at h0
      exact h0⟩
  refine ⟨e, ?_, ?_, ?_⟩
  · rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm, BoundedContinuousFunction.norm_le zero_le_one]
    intro s
    change ‖(fR s : ℂ)‖ ≤ 1
    rw [Complex.norm_real, Real.norm_of_nonneg (hf01 s).1]
    exact (hf01 s).2
  · intro s hs
    change (fR s : ℂ) = 1
    rw [hf1 hs]; simp
  · intro s
    change ‖(fR s : ℂ) - 1‖ ≤ 1
    have heq : (fR s : ℂ) - 1 = ((fR s - 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_le]
    rcases hf01 s with ⟨h0, h1⟩
    constructor <;> linarith

lemma extend_functional_of_isometry {X W : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    (ξ : X →L[ℂ] W) (hξ : Isometry ξ) (F : StrongDual ℂ X) :
    ∃ Fext : StrongDual ℂ W, (∀ x, Fext (ξ x) = F x) ∧ ‖Fext‖ ≤ ‖F‖ := by
  let R : Submodule ℂ W := LinearMap.range ξ.toLinearMap
  have hξ_norm : ∀ x, ‖ξ x‖ = ‖x‖ := fun x => hξ.norm_map_of_map_zero (map_zero ξ) x
  let fR_fun : R → ℂ := fun w => F w.prop.choose
  have hfR_eq : ∀ x : X, ∀ (h : ξ x ∈ R), fR_fun ⟨ξ x, h⟩ = F x := fun x h => by
    have heq : ξ h.choose = ξ x := h.choose_spec
    exact congrArg F (hξ.injective heq)
  let fR : StrongDual ℂ R :=
    LinearMap.mkContinuous
      { toFun := fR_fun
        map_add' := fun w₁ w₂ => by
          obtain ⟨x₁, hx₁⟩ := w₁.prop
          obtain ⟨x₂, hx₂⟩ := w₂.prop
          have hw₁ : w₁ = ⟨ξ x₁, ⟨x₁, rfl⟩⟩ := Subtype.ext hx₁.symm
          have hw₂ : w₂ = ⟨ξ x₂, ⟨x₂, rfl⟩⟩ := Subtype.ext hx₂.symm
          have hw₁₂ : w₁ + w₂ = ⟨ξ (x₁ + x₂), ⟨x₁ + x₂, rfl⟩⟩ :=
            Subtype.ext (by change w₁.val + w₂.val = ξ (x₁ + x₂); rw [← hx₁, ← hx₂, map_add]; rfl)
          rw [hw₁₂, hw₁, hw₂, hfR_eq (x₁ + x₂) ⟨x₁ + x₂, rfl⟩,
            hfR_eq x₁ ⟨x₁, rfl⟩, hfR_eq x₂ ⟨x₂, rfl⟩, map_add]
        map_smul' := fun c w => by
          obtain ⟨x, hx⟩ := w.prop
          have hw : w = ⟨ξ x, ⟨x, rfl⟩⟩ := Subtype.ext hx.symm
          have hcw : c • w = ⟨ξ (c • x), ⟨c • x, rfl⟩⟩ :=
            Subtype.ext (by change c • w.val = ξ (c • x); rw [← hx, map_smul]; rfl)
          rw [hcw, hw, hfR_eq (c • x) ⟨c • x, rfl⟩, hfR_eq x ⟨x, rfl⟩, map_smul]; rfl }
      ‖F‖ fun w => by
        obtain ⟨x, hx⟩ := w.prop
        have hw : w = ⟨ξ x, ⟨x, rfl⟩⟩ := Subtype.ext hx.symm
        change ‖fR_fun w‖ ≤ ‖F‖ * ‖w.val‖
        rw [hw, hfR_eq x ⟨x, rfl⟩, hξ_norm x]
        exact F.le_opNorm x
  obtain ⟨Fext, hFext_ext, hFext_norm⟩ := exists_extension_norm_eq R fR
  refine ⟨Fext, fun x => ?_, ?_⟩
  · have h1 := hFext_ext ⟨ξ x, ⟨x, rfl⟩⟩
    exact h1.trans (hfR_eq x ⟨x, rfl⟩)
  · rw [hFext_norm]
    exact LinearMap.mkContinuous_norm_le _ (norm_nonneg F) _

lemma exists_weakDual_clusterPt {ι W : Type*} [Nonempty ι] [SemilatticeSup ι]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    (net : ι → StrongDual ℂ W) {R : ℝ} (hbd : ∀ i, ‖net i‖ ≤ R) :
    ∃ μ : StrongDual ℂ W, ‖μ‖ ≤ R ∧
      ∀ (w : W) (c : ℂ), Filter.Tendsto (fun i => net i w) Filter.atTop (nhds c) → μ w = c := by
  let K : Set (WeakDual ℂ W) := WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℂ W) R
  have hK : IsCompact K := WeakDual.isCompact_closedBall (0 : StrongDual ℂ W) R
  let wnet : ι → WeakDual ℂ W := fun i => StrongDual.toWeakDual (net i)
  have hmem : ∀ i, wnet i ∈ K := fun i => by
    change WeakDual.toStrongDual (StrongDual.toWeakDual (net i)) ∈ Metric.closedBall 0 R
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hbd i
  have hle : Filter.map wnet Filter.atTop ≤ Filter.principal K :=
    Filter.le_principal_iff.mpr (Filter.mem_map.mpr (Filter.Eventually.of_forall hmem))
  obtain ⟨μw, hμw_mem, hμw_cl⟩ := hK.exists_clusterPt hle
  refine ⟨WeakDual.toStrongDual μw, ?_, ?_⟩
  · simpa [K, Metric.mem_closedBall, dist_zero_right] using hμw_mem
  · intro w c htend
    let ev : WeakDual ℂ W → ℂ := fun φ => φ w
    have hev_cont : Continuous ev := WeakBilin.eval_continuous (topDualPairing ℂ W) w
    have hcl_ev : ClusterPt (ev μw) (Filter.map ev (Filter.map wnet Filter.atTop)) :=
      hμw_cl.map hev_cont.continuousAt Filter.tendsto_map
    rw [Filter.map_map] at hcl_ev
    have hcl_nhds : ClusterPt (ev μw) (nhds c) := hcl_ev.mono htend
    exact eq_of_nhds_neBot hcl_nhds

/-- Extension of a right `C₀(S, ℂ)`-module morphism `φ : X →L[ℂ] (C(OnePoint S, ℂ) →L[ℂ] ℂ)` along
an isometric morphism `ξ : X →L[ℂ] W` with norm bound `‖ψ‖ ≤ 7 * ‖φ‖`. -/
theorem extend_dual_onePoint [LocallyCompactSpace S]
    {X W : Type u}
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    {actX : X → C₀(S, ℂ) → X}
    {actW : W → C₀(S, ℂ) → W} (hactW : IsRightBanachModule actW)
    (ξ : X →L[ℂ] W) (hξ_mod : IsRightModuleMorphism actX actW ξ) (hξ_iso : Isometry ξ)
    (φ : X →L[ℂ] (C(OnePoint S, ℂ) →L[ℂ] ℂ))
    (hφ_mod : ∀ x (a : C₀(S, ℂ)) (g : C(OnePoint S, ℂ)), φ (actX x a) g = φ x (c0ToOnePoint a * g)) :
    ∃ ψ : W →L[ℂ] (C(OnePoint S, ℂ) →L[ℂ] ℂ),
      (∀ x, ψ (ξ x) = φ x) ∧
      (∀ w (a : C₀(S, ℂ)) (g : C(OnePoint S, ℂ)), ψ (actW w a) g = ψ w (c0ToOnePoint a * g)) ∧
      ‖ψ‖ ≤ 7 * ‖φ‖ := by
  choose eL heL_norm heL_one heL_sub using fun L : TopologicalSpace.Compacts S =>
    exists_approxUnit_elem L
  have heL_tendsto : ∀ a : C₀(S, ℂ),
      Filter.Tendsto (fun L : TopologicalSpace.Compacts S => a * eL L) Filter.atTop (nhds a) := by
    intro a
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hmem : a ⁻¹' Metric.ball (0 : ℂ) (ε / 2) ∈ Filter.cocompact S :=
      a.zero_at_infty' (Metric.ball_mem_nhds (0 : ℂ) (by linarith))
    obtain ⟨K, hKc, hKsub⟩ := Filter.hasBasis_cocompact.mem_iff.mp hmem
    let L₀ : TopologicalSpace.Compacts S := ⟨K, hKc⟩
    rw [Filter.eventually_atTop]
    refine ⟨L₀, fun L hL => ?_⟩
    rw [dist_eq_norm]
    have hle : ‖a * eL L - a‖ ≤ ε / 2 := by
      rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm, BoundedContinuousFunction.norm_le (by linarith)]
      intro s
      change ‖a s * eL L s - a s‖ ≤ ε / 2
      by_cases hs : s ∈ L
      · rw [heL_one L s hs, mul_one, sub_self, norm_zero]; linarith
      · have hsK : s ∉ K := fun h => hs (hL h)
        have hlt : ‖a s‖ < ε / 2 := by
          simpa [Metric.mem_ball, dist_zero_right] using hKsub hsK
        calc ‖a s * eL L s - a s‖ = ‖a s * (eL L s - 1)‖ := by ring_nf
          _ = ‖a s‖ * ‖eL L s - 1‖ := norm_mul _ _
          _ ≤ ‖a s‖ * 1 := mul_le_mul_of_nonneg_left (heL_sub L s) (norm_nonneg _)
          _ = ‖a s‖ := mul_one _
          _ ≤ ε / 2 := hlt.le
    linarith
  -- Step 1: weak* cluster point lam of Hahn-Banach extensions of x ↦ φ x (c0ToOnePoint (eL L))
  have hlamL_ex : ∀ L : TopologicalSpace.Compacts S, ∃ lamL : StrongDual ℂ W,
      (∀ x, lamL (ξ x) = φ x (c0ToOnePoint (eL L))) ∧ ‖lamL‖ ≤ ‖φ‖ := by
    intro L
    let αL : StrongDual ℂ X :=
      LinearMap.mkContinuous
        { toFun := fun x => φ x (c0ToOnePoint (eL L))
          map_add' := fun x₁ x₂ => by rw [map_add]; rfl
          map_smul' := fun c x => by rw [map_smul]; rfl }
        ‖φ‖ fun x => by
          calc ‖φ x (c0ToOnePoint (eL L))‖
              ≤ ‖φ x‖ * ‖c0ToOnePoint (eL L)‖ := (φ x).le_opNorm _
            _ ≤ (‖φ‖ * ‖x‖) * 1 := by
                rw [norm_c0ToOnePoint]
                exact mul_le_mul (φ.le_opNorm x) (heL_norm L) (norm_nonneg _) (by positivity)
            _ = ‖φ‖ * ‖x‖ := mul_one _
    obtain ⟨lamL, hlamL_ext, hlamL_norm⟩ := extend_functional_of_isometry ξ hξ_iso αL
    refine ⟨lamL, hlamL_ext, hlamL_norm.trans (LinearMap.mkContinuous_norm_le _ (norm_nonneg φ) _)⟩
  choose lamL hlamL_ext hlamL_norm using hlamL_ex
  obtain ⟨lam, hlam_norm, hlam_cl⟩ := exists_weakDual_clusterPt lamL hlamL_norm
  have hlam_act : ∀ x (a : C₀(S, ℂ)), lam (actW (ξ x) a) = φ x (c0ToOnePoint a) := by
    intro x a
    refine hlam_cl (actW (ξ x) a) (φ x (c0ToOnePoint a)) ?_
    have heq : (fun L => lamL L (actW (ξ x) a)) = fun L => φ x (c0ToOnePoint (a * eL L)) := by
      ext L
      rw [← hξ_mod x a, hlamL_ext L (actX x a), hφ_mod x a (c0ToOnePoint (eL L))]
      congr 1; ext y; cases y with
      | infty => simp
      | coe s => rfl
    rw [heq]
    have hc0_cont : Continuous (c0ToOnePoint : C₀(S, ℂ) → C(OnePoint S, ℂ)) := by
      refine (LipschitzWith.of_dist_le_mul (K := 1) fun f₁ f₂ => ?_).continuous
      simp only [NNReal.coe_one, one_mul, dist_eq_norm]
      have hsub : c0ToOnePoint f₁ - c0ToOnePoint f₂ = c0ToOnePoint (f₁ - f₂) := by
        ext y; cases y with
        | infty => simp
        | coe s => rfl
      rw [hsub, norm_c0ToOnePoint]
    exact ((φ x).continuous.comp hc0_cont).continuousAt.tendsto.comp (heL_tendsto a)
  -- Step 2: defect θ x = φ x 1 - lam (ξ x), extend to θ₀, damp by (1 - eL), weak* cluster point theta
  let θ : StrongDual ℂ X :=
    LinearMap.mkContinuous
      { toFun := fun x => φ x 1 - lam (ξ x)
        map_add' := fun x₁ x₂ => by rw [map_add, map_add, map_add]; simp only [FunLike.coe_add, Pi.add_apply]; ring
        map_smul' := fun c x => by
          rw [map_smul, map_smul, map_smul]
          simp only [RingHom.id_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; ring }
      (2 * ‖φ‖) fun x => by
        have hξn : ‖ξ x‖ = ‖x‖ := hξ_iso.norm_map_of_map_zero (map_zero ξ) x
        calc ‖φ x 1 - lam (ξ x)‖ ≤ ‖φ x 1‖ + ‖lam (ξ x)‖ := norm_sub_le _ _
          _ ≤ ‖φ x‖ * ‖(1 : C(OnePoint S, ℂ))‖ + ‖lam‖ * ‖ξ x‖ :=
              add_le_add ((φ x).le_opNorm 1) (lam.le_opNorm (ξ x))
          _ ≤ (‖φ‖ * ‖x‖) * 1 + ‖φ‖ * ‖x‖ := by
              rw [hξn]
              refine add_le_add ?_ (mul_le_mul_of_nonneg_right hlam_norm (norm_nonneg x))
              exact mul_le_mul (φ.le_opNorm x) (by
                rw [ContinuousMap.norm_le _ zero_le_one]; intro _; simp) (norm_nonneg _) (by positivity)
          _ = 2 * ‖φ‖ * ‖x‖ := by ring
  have hθ_vanish : ∀ x (a : C₀(S, ℂ)), θ (actX x a) = 0 := fun x a => by
    change φ (actX x a) 1 - lam (ξ (actX x a)) = 0
    rw [hφ_mod x a 1, mul_one, hξ_mod x a, hlam_act x a, sub_self]
  obtain ⟨θ₀, hθ₀_ext, hθ₀_norm⟩ := extend_functional_of_isometry ξ hξ_iso θ
  have hθ₀_le : ‖θ₀‖ ≤ 2 * ‖φ‖ := hθ₀_norm.trans (LinearMap.mkContinuous_norm_le _ (by positivity) _)
  let θL : TopologicalSpace.Compacts S → StrongDual ℂ W := fun L =>
    LinearMap.mkContinuous
      { toFun := fun w => θ₀ (w - actW w (eL L))
        map_add' := fun w₁ w₂ => by
          rw [hactW.1 w₁ w₂ (eL L), show (w₁ + w₂) - (actW w₁ (eL L) + actW w₂ (eL L)) =
            (w₁ - actW w₁ (eL L)) + (w₂ - actW w₂ (eL L)) by abel, map_add]
        map_smul' := fun c w => by
          rw [hactW.2.2.1 c w (eL L), ← smul_sub, map_smul]; rfl }
      (4 * ‖φ‖) fun w => by
        calc ‖θ₀ (w - actW w (eL L))‖ ≤ ‖θ₀‖ * ‖w - actW w (eL L)‖ := θ₀.le_opNorm _
          _ ≤ (2 * ‖φ‖) * (‖w‖ + ‖actW w (eL L)‖) :=
              mul_le_mul hθ₀_le (norm_sub_le _ _) (norm_nonneg _) (by positivity)
          _ ≤ (2 * ‖φ‖) * (‖w‖ + ‖w‖ * 1) := by
              refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by positivity)
              exact (hactW.2.2.2.2.2 w (eL L)).trans
                (mul_le_mul_of_nonneg_left (heL_norm L) (norm_nonneg w))
          _ = 4 * ‖φ‖ * ‖w‖ := by ring
  have hθL_norm : ∀ L, ‖θL L‖ ≤ 4 * ‖φ‖ := fun L =>
    LinearMap.mkContinuous_norm_le _ (by positivity) _
  obtain ⟨theta, htheta_norm, htheta_cl⟩ := exists_weakDual_clusterPt θL hθL_norm
  have htheta_ext : ∀ x, theta (ξ x) = φ x 1 - lam (ξ x) := by
    intro x
    refine htheta_cl (ξ x) (φ x 1 - lam (ξ x)) ?_
    have hconst : (fun L => θL L (ξ x)) = fun _ => φ x 1 - lam (ξ x) := by
      ext L
      change θ₀ (ξ x - actW (ξ x) (eL L)) = φ x 1 - lam (ξ x)
      rw [← hξ_mod x (eL L), ← map_sub, hθ₀_ext (x - actX x (eL L)), map_sub, hθ_vanish x (eL L), sub_zero]
      rfl
    rw [hconst]
    exact tendsto_const_nhds
  have htheta_vanish : ∀ w (a : C₀(S, ℂ)), theta (actW w a) = 0 := by
    intro w a
    refine htheta_cl (actW w a) 0 ?_
    rw [Metric.tendsto_nhds]
    intro ε hε
    have ht0 : Filter.Tendsto (fun L => ‖a - a * eL L‖) Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun L => dist (a * eL L) a) Filter.atTop (nhds 0) :=
        tendsto_iff_dist_tendsto_zero.mp (heL_tendsto a)
      simpa [dist_eq_norm, norm_sub_rev] using h1
    have hev := (Metric.tendsto_nhds.mp ht0) (ε / (‖θ₀‖ * ‖w‖ + 1)) (div_pos hε (by positivity))
    refine hev.mono fun L hL => ?_
    rw [dist_zero_right] at hL ⊢
    change ‖θ₀ (actW w a - actW (actW w a) (eL L))‖ < ε
    have hact_sub : actW w a - actW (actW w a) (eL L) = actW w (a - a * eL L) := by
      rw [← hactW.2.2.2.2.1 w a (eL L)]
      have h1 := hactW.2.1 w (a - a * eL L) (a * eL L)
      rw [sub_add_cancel] at h1
      exact (eq_sub_of_add_eq h1.symm).symm
    rw [hact_sub]
    have hnorm_a : ‖a - a * eL L‖ < ε / (‖θ₀‖ * ‖w‖ + 1) := by
      rwa [Real.norm_of_nonneg (norm_nonneg _)] at hL
    calc ‖θ₀ (actW w (a - a * eL L))‖
        ≤ ‖θ₀‖ * ‖actW w (a - a * eL L)‖ := θ₀.le_opNorm _
      _ ≤ ‖θ₀‖ * (‖w‖ * ‖a - a * eL L‖) :=
          mul_le_mul_of_nonneg_left (hactW.2.2.2.2.2 w _) (norm_nonneg θ₀)
      _ = (‖θ₀‖ * ‖w‖) * ‖a - a * eL L‖ := (mul_assoc _ _ _).symm
      _ ≤ (‖θ₀‖ * ‖w‖ + 1) * ‖a - a * eL L‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (‖θ₀‖ * ‖w‖ + 1) * (ε / (‖θ₀‖ * ‖w‖ + 1)) :=
          mul_lt_mul_of_pos_left hnorm_a (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  -- Step 3: assemble ψ w g := lam (actW w (onePointToC0 g)) + g ∞ * (lam w + theta w)
  have h1p_add : ∀ g₁ g₂ : C(OnePoint S, ℂ),
      onePointToC0 (g₁ + g₂) = onePointToC0 g₁ + onePointToC0 g₂ := fun g₁ g₂ => by
    ext s; change (g₁ s + g₂ s) - (g₁ OnePoint.infty + g₂ OnePoint.infty) =
      (g₁ s - g₁ OnePoint.infty) + (g₂ s - g₂ OnePoint.infty); ring
  have h1p_smul : ∀ (c : ℂ) (g : C(OnePoint S, ℂ)),
      onePointToC0 (c • g) = c • onePointToC0 g := fun c g => by
    ext s; change c * g s - c * g OnePoint.infty = c * (g s - g OnePoint.infty); ring
  let ψw : W → (C(OnePoint S, ℂ) →L[ℂ] ℂ) := fun w =>
    LinearMap.mkContinuous
      { toFun := fun g => lam (actW w (onePointToC0 g)) + g OnePoint.infty * (lam w + theta w)
        map_add' := fun g₁ g₂ => by
          rw [h1p_add, hactW.2.1, map_add]
          simp only [ContinuousMap.add_apply]; ring
        map_smul' := fun c g => by
          rw [h1p_smul, hactW.2.2.2.1, map_smul]
          simp only [RingHom.id_apply, ContinuousMap.smul_apply, smul_eq_mul]; ring }
      (7 * ‖φ‖ * ‖w‖) fun g => by
        calc ‖lam (actW w (onePointToC0 g)) + g OnePoint.infty * (lam w + theta w)‖
            ≤ ‖lam (actW w (onePointToC0 g))‖ + ‖g OnePoint.infty * (lam w + theta w)‖ := norm_add_le _ _
          _ ≤ ‖lam‖ * ‖actW w (onePointToC0 g)‖ + ‖g OnePoint.infty‖ * (‖lam w‖ + ‖theta w‖) :=
              add_le_add (lam.le_opNorm _) (by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _))
          _ ≤ ‖φ‖ * (‖w‖ * (2 * ‖g‖)) + ‖g‖ * (‖φ‖ * ‖w‖ + 4 * ‖φ‖ * ‖w‖) := by
              refine add_le_add ?_ ?_
              · exact mul_le_mul hlam_norm
                  ((hactW.2.2.2.2.2 w _).trans (mul_le_mul_of_nonneg_left (norm_onePointToC0_le g) (norm_nonneg w)))
                  (norm_nonneg _) (norm_nonneg φ)
              · exact mul_le_mul (ContinuousMap.norm_coe_le_norm g OnePoint.infty)
                  (add_le_add ((lam.le_opNorm w).trans (mul_le_mul_of_nonneg_right hlam_norm (norm_nonneg w)))
                    ((theta.le_opNorm w).trans (mul_le_mul_of_nonneg_right htheta_norm (norm_nonneg w))))
                  (by positivity) (norm_nonneg g)
          _ = 7 * ‖φ‖ * ‖w‖ * ‖g‖ := by ring
  have hψw_norm : ∀ w, ‖ψw w‖ ≤ 7 * ‖φ‖ * ‖w‖ := fun w =>
    LinearMap.mkContinuous_norm_le _ (by positivity) _
  let ψ : W →L[ℂ] (C(OnePoint S, ℂ) →L[ℂ] ℂ) :=
    LinearMap.mkContinuous
      { toFun := ψw
        map_add' := fun w₁ w₂ => by
          ext g
          change lam (actW (w₁ + w₂) (onePointToC0 g)) + g OnePoint.infty * (lam (w₁ + w₂) + theta (w₁ + w₂)) =
            (lam (actW w₁ (onePointToC0 g)) + g OnePoint.infty * (lam w₁ + theta w₁)) +
            (lam (actW w₂ (onePointToC0 g)) + g OnePoint.infty * (lam w₂ + theta w₂))
          rw [hactW.1, map_add, map_add, map_add]; ring
        map_smul' := fun c w => by
          ext g
          change lam (actW (c • w) (onePointToC0 g)) + g OnePoint.infty * (lam (c • w) + theta (c • w)) =
            c * (lam (actW w (onePointToC0 g)) + g OnePoint.infty * (lam w + theta w))
          rw [hactW.2.2.1, map_smul, map_smul, map_smul]
          simp only [smul_eq_mul]; ring }
      (7 * ‖φ‖) hψw_norm
  refine ⟨ψ, ?_, ?_, LinearMap.mkContinuous_norm_le _ (by positivity) _⟩
  · intro x
    ext g
    change lam (actW (ξ x) (onePointToC0 g)) + g OnePoint.infty * (lam (ξ x) + theta (ξ x)) = φ x g
    rw [hlam_act x (onePointToC0 g), htheta_ext x]
    have hconst : ContinuousMap.const (OnePoint S) (g OnePoint.infty) = (g OnePoint.infty) • (1 : C(OnePoint S, ℂ)) := by
      ext y; simp
    calc φ x (c0ToOnePoint (onePointToC0 g)) + g OnePoint.infty * (lam (ξ x) + (φ x 1 - lam (ξ x)))
        = φ x (c0ToOnePoint (onePointToC0 g)) + g OnePoint.infty * φ x 1 := by ring
      _ = φ x (c0ToOnePoint (onePointToC0 g) + (g OnePoint.infty) • (1 : C(OnePoint S, ℂ))) := by
          rw [map_add, map_smul, smul_eq_mul]
      _ = φ x (c0ToOnePoint (onePointToC0 g) + ContinuousMap.const (OnePoint S) (g OnePoint.infty)) := by
          rw [hconst]
      _ = φ x g := by rw [c0ToOnePoint_onePointToC0 g]
  · intro w a g
    change lam (actW (actW w a) (onePointToC0 g)) + g OnePoint.infty * (lam (actW w a) + theta (actW w a)) =
      lam (actW w (onePointToC0 (c0ToOnePoint a * g))) + (c0ToOnePoint a * g) OnePoint.infty * (lam w + theta w)
    rw [htheta_vanish w a, add_zero, ← hactW.2.2.2.2.1 w a (onePointToC0 g)]
    have hinf0 : (c0ToOnePoint a * g) OnePoint.infty = 0 := by simp
    rw [hinf0, zero_mul, add_zero]
    have hmul_eq : onePointToC0 (c0ToOnePoint a * g) = a * onePointToC0 g + (g OnePoint.infty) • a := by
      ext s
      simp only [onePointToC0_apply, ZeroAtInftyContinuousMap.coe_add,
        ZeroAtInftyContinuousMap.coe_mul, ZeroAtInftyContinuousMap.coe_smul,
        Pi.add_apply, Pi.mul_apply, Pi.smul_apply, ContinuousMap.mul_apply,
        c0ToOnePoint_coe, c0ToOnePoint_infty, zero_mul, sub_zero, smul_eq_mul]
      ring
    rw [hmul_eq, hactW.2.1, hactW.2.2.2.1, map_add, map_smul, smul_eq_mul]

end ExtendOnePoint

section BackwardAssembly

section GelfandTransfer

variable {S : Type u} [MeasurableSpace S]

/-- Isometric linear equivalence `L_∞(S, μ) ≃ₗᵢ[ℂ] C(Spec(L_∞(S, μ)), ℂ)` from the Gelfand
transform. -/
noncomputable def gelfandLI (μ : Measure S) :
    Lp ℂ ∞ μ ≃ₗᵢ[ℂ] C(WeakDual.characterSpace ℂ (LinftyAlg μ), ℂ) where
  toFun z := gelfandStarTransform (LinftyAlg μ) ⟨z⟩
  invFun g := ((gelfandStarTransform (LinftyAlg μ)).symm g).val
  left_inv z := by
    have h := (gelfandStarTransform (LinftyAlg μ)).symm_apply_apply ⟨z⟩
    exact congrArg LinftyAlg.val h
  right_inv g := (gelfandStarTransform (LinftyAlg μ)).apply_symm_apply g
  map_add' z₁ z₂ := map_add (gelfandStarTransform (LinftyAlg μ)) ⟨z₁⟩ ⟨z₂⟩
  map_smul' c z := map_smul (gelfandStarTransform (LinftyAlg μ)) c ⟨z⟩
  norm_map' z :=
    (gelfandTransform_isometry (LinftyAlg μ)).norm_map_of_map_zero
      (map_zero (WeakDual.gelfandTransform ℂ (LinftyAlg μ))) ⟨z⟩

lemma gelfandLI_c0LinftyAction [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
    [BorelSpace S] (μ : Measure S) (f : C₀(S, ℂ)) (z : Lp ℂ ∞ μ) :
    gelfandLI μ (c0LinftyAction μ f z) = ((c0ToOnePoint f).comp (gelfandPi μ)) * gelfandLI μ z := by
  ext χ
  have hmul : (⟨c0LinftyAction μ f z⟩ : LinftyAlg μ) = phiOnePoint μ (c0ToOnePoint f) * ⟨z⟩ :=
    LinftyAlg.ext (phiOnePoint_c0ToOnePoint_mul μ f z).symm
  change χ ⟨c0LinftyAction μ f z⟩ = c0ToOnePoint f (gelfandPi μ χ) * χ ⟨z⟩
  rw [hmul, map_mul, gelfandPi_apply_eval μ χ (c0ToOnePoint f)]

lemma gelfandLI_symm_mul [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
    [BorelSpace S] (μ : Measure S) (f : C₀(S, ℂ))
    (g : C(WeakDual.characterSpace ℂ (LinftyAlg μ), ℂ)) :
    (gelfandLI μ).symm (((c0ToOnePoint f).comp (gelfandPi μ)) * g) =
      c0LinftyAction μ f ((gelfandLI μ).symm g) := by
  apply (gelfandLI μ).injective
  rw [LinearIsometryEquiv.apply_symm_apply, gelfandLI_c0LinftyAction,
    LinearIsometryEquiv.apply_symm_apply]

end GelfandTransfer

section ExtendDualLinfty

variable {S : Type u} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [MeasurableSpace S] [BorelSpace S]

/-- Bounded extension of right `C₀(S, ℂ)`-module morphisms into `L_∞(S, μ)*` when `gelfandPi μ`
has fiber cardinality uniformly bounded by `N`. -/
theorem extend_dual_Linfty (μ : Measure S) {N : ℕ}
    (hfib : ∀ (y : OnePoint S) (x : Fin (N + 1) → WeakDual.characterSpace ℂ (LinftyAlg μ)),
      Function.Injective x → (∀ i, gelfandPi μ (x i) = y) → False)
    {X W : Type u}
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    {actX : X → C₀(S, ℂ) → X}
    {actW : W → C₀(S, ℂ) → W} (hactW : IsRightBanachModule actW)
    (ξ : X →L[ℂ] W) (hξ_mod : IsRightModuleMorphism actX actW ξ) (hξ_iso : Isometry ξ)
    (φ : X →L[ℂ] StrongDual ℂ (Lp ℂ ∞ μ))
    (hφ_mod : ∀ x (a : C₀(S, ℂ)) (z : Lp ℂ ∞ μ), φ (actX x a) z = φ x (c0LinftyAction μ a z)) :
    ∃ ψ : W →L[ℂ] StrongDual ℂ (Lp ℂ ∞ μ),
      (∀ x, ψ (ξ x) = φ x) ∧
      (∀ w (a : C₀(S, ℂ)) (z : Lp ℂ ∞ μ), ψ (actW w a) z = ψ w (c0LinftyAction μ a z)) ∧
      ‖ψ‖ ≤ 7 * (N : ℝ) * ‖φ‖ := by
  let K := WeakDual.characterSpace ℂ (LinftyAlg μ)
  let : MeasurableSpace K := borel K
  have : BorelSpace K := ⟨rfl⟩
  let : MeasurableSpace (OnePoint S) := borel (OnePoint S)
  have : BorelSpace (OnePoint S) := ⟨rfl⟩
  obtain ⟨J, P, hPJ, hJ_norm, hP_norm, hJ_equiv, hP_equiv⟩ :=
    exists_dual_retraction_of_fiber_bound (K := K) (Y := OnePoint S) (gelfandPi μ) hfib
  let E_inv : C(K, ℂ) →L[ℂ] Lp ℂ ∞ μ :=
    (gelfandLI μ).symm.toLinearIsometry.toContinuousLinearMap
  let E_fwd : Lp ℂ ∞ μ →L[ℂ] C(K, ℂ) :=
    (gelfandLI μ).toLinearIsometry.toContinuousLinearMap
  have hE_inv_norm : ∀ g : C(K, ℂ), ‖E_inv g‖ = ‖g‖ := fun g => (gelfandLI μ).symm.norm_map g
  have hE_fwd_norm : ∀ z : Lp ℂ ∞ μ, ‖E_fwd z‖ = ‖z‖ := fun z => (gelfandLI μ).norm_map z
  let Φ : X →L[ℂ] (C(K, ℂ) →L[ℂ] ℂ) :=
    LinearMap.mkContinuous
      { toFun := fun x => (φ x).comp E_inv
        map_add' := fun x₁ x₂ => by ext g; simp
        map_smul' := fun c x => by ext g; simp }
      ‖φ‖ fun x => by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g => ?_
        change ‖φ x (E_inv g)‖ ≤ ‖φ‖ * ‖x‖ * ‖g‖
        calc ‖φ x (E_inv g)‖ ≤ ‖φ x‖ * ‖E_inv g‖ := (φ x).le_opNorm _
          _ = ‖φ x‖ * ‖g‖ := by rw [hE_inv_norm]
          _ ≤ (‖φ‖ * ‖x‖) * ‖g‖ := mul_le_mul_of_nonneg_right (φ.le_opNorm x) (norm_nonneg g)
  have hΦ_norm : ∀ x, ‖Φ x‖ ≤ ‖φ‖ * ‖x‖ := fun x =>
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g => by
      change ‖φ x (E_inv g)‖ ≤ ‖φ‖ * ‖x‖ * ‖g‖
      calc ‖φ x (E_inv g)‖ ≤ ‖φ x‖ * ‖E_inv g‖ := (φ x).le_opNorm _
        _ = ‖φ x‖ * ‖g‖ := by rw [hE_inv_norm]
        _ ≤ (‖φ‖ * ‖x‖) * ‖g‖ := mul_le_mul_of_nonneg_right (φ.le_opNorm x) (norm_nonneg g)
  have hΦ_mod : ∀ x (a : C₀(S, ℂ)),
      Φ (actX x a) = mulRight (Φ x) ((c0ToOnePoint a).comp (gelfandPi μ)) := by
    intro x a
    ext g
    change φ (actX x a) ((gelfandLI μ).symm g) =
      φ x ((gelfandLI μ).symm (((c0ToOnePoint a).comp (gelfandPi μ)) * g))
    rw [hφ_mod x a, gelfandLI_symm_mul]
  let φj : Fin N → (X →L[ℂ] (C(OnePoint S, ℂ) →L[ℂ] ℂ)) := fun j =>
    (ContinuousLinearMap.proj j).comp (J.comp Φ)
  have hφj_norm : ∀ j, ‖φj j‖ ≤ ‖φ‖ := fun j => by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg φ) fun x => ?_
    change ‖J (Φ x) j‖ ≤ ‖φ‖ * ‖x‖
    exact (hJ_norm (Φ x) j).trans (hΦ_norm x)
  have hφj_mod : ∀ j x (a : C₀(S, ℂ)) (g : C(OnePoint S, ℂ)),
      φj j (actX x a) g = φj j x (c0ToOnePoint a * g) := by
    intro j x a g
    change J (Φ (actX x a)) j g = J (Φ x) j (c0ToOnePoint a * g)
    rw [hΦ_mod x a, hJ_equiv (Φ x) (c0ToOnePoint a) j]
    rfl
  choose ψj hψj_ext hψj_mod hψj_norm using fun j =>
    extend_dual_onePoint hactW ξ hξ_mod hξ_iso (φj j) (hφj_mod j)
  let pack : W →L[ℂ] (Fin N → (C(OnePoint S, ℂ) →L[ℂ] ℂ)) := ContinuousLinearMap.pi ψj
  have hpack_norm : ∀ w, ‖pack w‖ ≤ 7 * ‖φ‖ * ‖w‖ := fun w => by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro j
    change ‖ψj j w‖ ≤ 7 * ‖φ‖ * ‖w‖
    calc ‖ψj j w‖ ≤ ‖ψj j‖ * ‖w‖ := (ψj j).le_opNorm w
      _ ≤ (7 * ‖φj j‖) * ‖w‖ := mul_le_mul_of_nonneg_right (hψj_norm j) (norm_nonneg w)
      _ ≤ (7 * ‖φ‖) * ‖w‖ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hφj_norm j) (by norm_num)) (norm_nonneg w)
  let Ψ : W →L[ℂ] (C(K, ℂ) →L[ℂ] ℂ) := P.comp pack
  have hΨ_norm : ∀ w, ‖Ψ w‖ ≤ 7 * (N : ℝ) * ‖φ‖ * ‖w‖ := fun w => by
    change ‖P (pack w)‖ ≤ 7 * (N : ℝ) * ‖φ‖ * ‖w‖
    calc ‖P (pack w)‖ ≤ (N : ℝ) * ‖pack w‖ := hP_norm (pack w)
      _ ≤ (N : ℝ) * (7 * ‖φ‖ * ‖w‖) := mul_le_mul_of_nonneg_left (hpack_norm w) (Nat.cast_nonneg N)
      _ = 7 * (N : ℝ) * ‖φ‖ * ‖w‖ := by ring
  let ψ : W →L[ℂ] StrongDual ℂ (Lp ℂ ∞ μ) :=
    LinearMap.mkContinuous
      { toFun := fun w => (Ψ w).comp E_fwd
        map_add' := fun w₁ w₂ => by ext z; simp
        map_smul' := fun c w => by ext z; simp }
      (7 * (N : ℝ) * ‖φ‖) fun w => by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
        change ‖Ψ w (E_fwd z)‖ ≤ 7 * (N : ℝ) * ‖φ‖ * ‖w‖ * ‖z‖
        calc ‖Ψ w (E_fwd z)‖ ≤ ‖Ψ w‖ * ‖E_fwd z‖ := (Ψ w).le_opNorm _
          _ = ‖Ψ w‖ * ‖z‖ := by rw [hE_fwd_norm]
          _ ≤ (7 * (N : ℝ) * ‖φ‖ * ‖w‖) * ‖z‖ :=
              mul_le_mul_of_nonneg_right (hΨ_norm w) (norm_nonneg z)
  refine ⟨ψ, ?_, ?_, LinearMap.mkContinuous_norm_le _ (by positivity) _⟩
  · intro x
    ext z
    have hpack_x : pack (ξ x) = J (Φ x) := by
      ext j g
      change ψj j (ξ x) g = J (Φ x) j g
      rw [hψj_ext j x]
      rfl
    change P (pack (ξ x)) (gelfandLI μ z) = φ x z
    rw [hpack_x, hPJ (Φ x)]
    change φ x ((gelfandLI μ).symm (gelfandLI μ z)) = φ x z
    rw [LinearIsometryEquiv.symm_apply_apply]
  · intro w a z
    have hpack_act : pack (actW w a) = fun j => mulRight (pack w j) (c0ToOnePoint a) := by
      ext j g
      change ψj j (actW w a) g = ψj j w (c0ToOnePoint a * g)
      exact hψj_mod j w a g
    change P (pack (actW w a)) (gelfandLI μ z) = P (pack w) (gelfandLI μ (c0LinftyAction μ a z))
    rw [hpack_act, hP_equiv (pack w) (c0ToOnePoint a), gelfandLI_c0LinftyAction]
    rfl

end ExtendDualLinfty

section BackwardMain

theorem backward_direction {S : Type u} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
    [MeasurableSpace S] [BorelSpace S] (μ : Measure S) [IsFiniteMeasure μ]
    (hS : ∀ s : S, essentialMultiplicity μ s < ⊤)
    (hInf : essentialMultiplicityAtInfty μ < ⊤) :
    IsStrictlyFlat (c0LinftyAction μ) := by
  obtain ⟨N, hN, hSN, hInfN⟩ := exists_uniform_multiplicity_bound μ hS hInf
  have hfib := fiber_bound_of_uniform_multiplicity μ hSN hInfN
  intro X _ _ _ actX hactX Y _ _ _ actY hactY ξ hξ_mod hξ_iso TX _ _ ιX hTX TY _ _ ιY hTY
  have : CompleteSpace TY := hTY.1
  have hξ_norm : ∀ x, ‖ξ x‖ = ‖x‖ := fun x => hξ_iso.norm_map_of_map_zero (map_zero ξ) x
  have hιX_bal : ∀ x (a : C₀(S, ℂ)) (z : Lp ℂ ∞ μ),
      ιX (TensorProduct.tmul ℂ (actX x a) z) = ιX (TensorProduct.tmul ℂ x (c0LinftyAction μ a z)) := by
    intro x a z
    apply sub_eq_zero.mp
    rw [← map_sub, ← norm_eq_zero, hTX.2.2]
    exact modProjTensorNorm_eq_zero_of_mem actX (c0LinftyAction μ)
      (Submodule.subset_span ⟨x, a, z, rfl⟩)
  have hιY_bal : ∀ y (a : C₀(S, ℂ)) (z : Lp ℂ ∞ μ),
      ιY (TensorProduct.tmul ℂ (actY y a) z) = ιY (TensorProduct.tmul ℂ y (c0LinftyAction μ a z)) := by
    intro y a z
    apply sub_eq_zero.mp
    rw [← map_sub, ← norm_eq_zero, hTY.2.2]
    exact modProjTensorNorm_eq_zero_of_mem actY (c0LinftyAction μ)
      (Submodule.subset_span ⟨y, a, z, rfl⟩)
  let Bop : X →ₗ[ℂ] Lp ℂ ∞ μ →ₗ[ℂ] TY :=
    { toFun := fun x =>
        { toFun := fun z => ιY (TensorProduct.tmul ℂ (ξ x) z)
          map_add' := fun z₁ z₂ => by rw [TensorProduct.tmul_add, map_add]
          map_smul' := fun c z => by rw [TensorProduct.tmul_smul, map_smul]; rfl }
      map_add' := fun x₁ x₂ => by
        ext z; change ιY (TensorProduct.tmul ℂ (ξ (x₁ + x₂)) z) = _
        rw [map_add, TensorProduct.add_tmul, map_add]; rfl
      map_smul' := fun c x => by
        ext z; change ιY (TensorProduct.tmul ℂ (ξ (c • x)) z) = _
        rw [map_smul, ← TensorProduct.smul_tmul', map_smul]; rfl }
  have hBop_bound : ∀ x (z : Lp ℂ ∞ μ), ‖Bop x z‖ ≤ 1 * ‖x‖ * ‖z‖ := fun x z => by
    change ‖ιY (TensorProduct.tmul ℂ (ξ x) z)‖ ≤ 1 * ‖x‖ * ‖z‖
    rw [hTY.2.2, one_mul, ← hξ_norm x]
    calc modProjTensorNorm actY (c0LinftyAction μ) (TensorProduct.tmul ℂ (ξ x) z)
        ≤ projCrossNorm Y (Lp ℂ ∞ μ) (TensorProduct.tmul ℂ (ξ x) z - 0) :=
            modProjTensorNorm_le_of_mem actY (c0LinftyAction μ) _ (Submodule.zero_mem _)
      _ = projCrossNorm Y (Lp ℂ ∞ μ) (TensorProduct.tmul ℂ (ξ x) z) := by rw [sub_zero]
      _ ≤ ‖ξ x‖ * ‖z‖ := projCrossNorm_tmul_le (ξ x) z
  have hBop_bal : ∀ x (a : C₀(S, ℂ)) (z : Lp ℂ ∞ μ),
      Bop (actX x a) z = Bop x (c0LinftyAction μ a z) := fun x a z => by
    change ιY (TensorProduct.tmul ℂ (ξ (actX x a)) z) =
      ιY (TensorProduct.tmul ℂ (ξ x) (c0LinftyAction μ a z))
    rw [hξ_mod x a, hιY_bal (ξ x) a z]
  obtain ⟨op, hop_eq, _⟩ := exists_clm_of_isModuleProjectiveTensor hTX (TensorProduct.lift Bop)
    zero_le_one (norm_lift_le_modProjTensorNorm actX (c0LinftyAction μ) Bop zero_le_one
      hBop_bound hBop_bal)
  have hop_tmul : ∀ x (z : Lp ℂ ∞ μ),
      op (ιX (TensorProduct.tmul ℂ x z)) = ιY (TensorProduct.tmul ℂ (ξ x) z) := fun x z => by
    rw [hop_eq (TensorProduct.tmul ℂ x z), TensorProduct.lift.tmul]
    rfl
  let c : ℝ := 1 / (7 * (N : ℝ))
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hc_pos : 0 < c := by positivity
  refine ⟨op, c, hop_tmul, hc_pos, fun u => ?_⟩
  obtain ⟨Λ, hΛ_norm, hΛ_u⟩ := exists_dual_vector'' ℂ u
  let φx : X → StrongDual ℂ (Lp ℂ ∞ μ) := fun x =>
    LinearMap.mkContinuous
      { toFun := fun z => Λ (ιX (TensorProduct.tmul ℂ x z))
        map_add' := fun z₁ z₂ => by rw [TensorProduct.tmul_add, map_add, map_add]
        map_smul' := fun k z => by rw [TensorProduct.tmul_smul, map_smul, map_smul]; rfl }
      ‖x‖ fun z => by
        calc ‖Λ (ιX (TensorProduct.tmul ℂ x z))‖
            ≤ ‖Λ‖ * ‖ιX (TensorProduct.tmul ℂ x z)‖ := Λ.le_opNorm _
          _ ≤ 1 * (‖x‖ * ‖z‖) := by
              refine mul_le_mul hΛ_norm ?_ (norm_nonneg _) zero_le_one
              rw [hTX.2.2]
              calc modProjTensorNorm actX (c0LinftyAction μ) (TensorProduct.tmul ℂ x z)
                  ≤ projCrossNorm X (Lp ℂ ∞ μ) (TensorProduct.tmul ℂ x z - 0) :=
                      modProjTensorNorm_le_of_mem actX (c0LinftyAction μ) _ (Submodule.zero_mem _)
                _ = projCrossNorm X (Lp ℂ ∞ μ) (TensorProduct.tmul ℂ x z) := by rw [sub_zero]
                _ ≤ ‖x‖ * ‖z‖ := projCrossNorm_tmul_le x z
          _ = ‖x‖ * ‖z‖ := one_mul _
  have hφx_norm : ∀ x, ‖φx x‖ ≤ 1 * ‖x‖ := fun x => by
    rw [one_mul]
    exact LinearMap.mkContinuous_norm_le _ (norm_nonneg x) _
  let φ : X →L[ℂ] StrongDual ℂ (Lp ℂ ∞ μ) :=
    LinearMap.mkContinuous
      { toFun := φx
        map_add' := fun x₁ x₂ => by
          ext z; change Λ (ιX (TensorProduct.tmul ℂ (x₁ + x₂) z)) =
            Λ (ιX (TensorProduct.tmul ℂ x₁ z)) + Λ (ιX (TensorProduct.tmul ℂ x₂ z))
          rw [TensorProduct.add_tmul, map_add, map_add]
        map_smul' := fun k x => by
          ext z; change Λ (ιX (TensorProduct.tmul ℂ (k • x) z)) =
            k * Λ (ιX (TensorProduct.tmul ℂ x z))
          rw [← TensorProduct.smul_tmul', map_smul, map_smul, smul_eq_mul] }
      1 hφx_norm
  have hφ_norm : ‖φ‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  have hφ_mod : ∀ x (a : C₀(S, ℂ)) (z : Lp ℂ ∞ μ),
      φ (actX x a) z = φ x (c0LinftyAction μ a z) := fun x a z => by
    change Λ (ιX (TensorProduct.tmul ℂ (actX x a) z)) =
      Λ (ιX (TensorProduct.tmul ℂ x (c0LinftyAction μ a z)))
    rw [hιX_bal x a z]
  obtain ⟨ψ, hψ_ext, hψ_mod, hψ_norm⟩ :=
    extend_dual_Linfty μ hfib hactY ξ hξ_mod hξ_iso φ hφ_mod
  have hψ_le : ‖ψ‖ ≤ 7 * (N : ℝ) :=
    hψ_norm.trans (by
      calc 7 * (N : ℝ) * ‖φ‖ ≤ 7 * (N : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left hφ_norm (by positivity)
        _ = 7 * (N : ℝ) := mul_one _)
  let BM : Y →ₗ[ℂ] Lp ℂ ∞ μ →ₗ[ℂ] ℂ :=
    { toFun := fun y => (ψ y).toLinearMap
      map_add' := fun y₁ y₂ => by ext z; change ψ (y₁ + y₂) z = ψ y₁ z + ψ y₂ z; simp
      map_smul' := fun k y => by ext z; change ψ (k • y) z = k * ψ y z; simp }
  have hBM_bound : ∀ y (z : Lp ℂ ∞ μ), ‖BM y z‖ ≤ (7 * (N : ℝ)) * ‖y‖ * ‖z‖ := fun y z => by
    change ‖ψ y z‖ ≤ (7 * (N : ℝ)) * ‖y‖ * ‖z‖
    calc ‖ψ y z‖ ≤ ‖ψ y‖ * ‖z‖ := (ψ y).le_opNorm z
      _ ≤ (‖ψ‖ * ‖y‖) * ‖z‖ := mul_le_mul_of_nonneg_right (ψ.le_opNorm y) (norm_nonneg z)
      _ ≤ ((7 * (N : ℝ)) * ‖y‖) * ‖z‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hψ_le (norm_nonneg y)) (norm_nonneg z)
  obtain ⟨M, hM_eq, hM_norm⟩ := exists_clm_of_isModuleProjectiveTensor hTY (TensorProduct.lift BM)
    (by positivity) (norm_lift_le_modProjTensorNorm actY (c0LinftyAction μ) BM (by positivity)
      hBM_bound hψ_mod)
  have hM_op_ιX : ∀ t : TensorProduct ℂ X (Lp ℂ ∞ μ), M (op (ιX t)) = Λ (ιX t) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x z =>
      rw [hop_tmul x z, hM_eq (TensorProduct.tmul ℂ (ξ x) z), TensorProduct.lift.tmul]
      change ψ (ξ x) z = Λ (ιX (TensorProduct.tmul ℂ x z))
      rw [hψ_ext x]
      rfl
    | add t₁ t₂ ih₁ ih₂ =>
      rw [map_add, map_add, map_add, map_add, ih₁, ih₂]
  have hM_op_all : ∀ v : TX, M (op v) = Λ v := by
    have hcl : IsClosed {v : TX | M (op v) = Λ v} :=
      isClosed_eq (M.continuous.comp op.continuous) Λ.continuous
    have hsub : Set.range ιX ⊆ {v : TX | M (op v) = Λ v} := by
      rintro _ ⟨t, rfl⟩
      exact hM_op_ιX t
    intro v
    exact hcl.closure_subset_iff.mpr hsub (hTX.2.1.closure_eq ▸ Set.mem_univ v)
  have hnorm_u : ‖u‖ ≤ (7 * (N : ℝ)) * ‖op u‖ := by
    calc ‖u‖ = ‖Λ u‖ := by
          rw [hΛ_u, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg u)]
      _ = ‖M (op u)‖ := by rw [hM_op_all u]
      _ ≤ ‖M‖ * ‖op u‖ := M.le_opNorm (op u)
      _ ≤ (7 * (N : ℝ)) * ‖op u‖ := mul_le_mul_of_nonneg_right hM_norm (norm_nonneg (op u))
  have h7N_pos : (0 : ℝ) < 7 * (N : ℝ) := by positivity
  calc c * ‖u‖ = ‖u‖ / (7 * (N : ℝ)) := by simp [c, div_eq_inv_mul]
    _ ≤ ((7 * (N : ℝ)) * ‖op u‖) / (7 * (N : ℝ)) :=
        div_le_div_of_nonneg_right hnorm_u h7N_pos.le
    _ = ‖op u‖ := mul_div_cancel_left₀ _ h7N_pos.ne'

end BackwardMain

end BackwardAssembly

end MO461210Proof

theorem OMA.solution : type_of% @OMA.S_mo_461210.main := by
  intro S _ _ _ _ _ μ _ _
  exact ⟨MO461210Proof.forward_direction μ, fun h => MO461210Proof.backward_direction μ h.1 h.2⟩
