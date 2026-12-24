import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H1_R1
import Mathlib

/-! Finite dimension of weight-two q-expansions via norms and finite evaluation sets. -/

open UpperHalfPlane
open scoped ModularForm MatrixGroups

namespace HasseDimension
noncomputable section

/-- A finite set of point evaluations detects level-one forms of a fixed weight. -/
theorem detects (k : ℤ) : ∃ S : Finset ℍ, ∀ f : ModularForm 𝒮ℒ k, (∀ z ∈ S, f z = 0) → f = 0 := by
  classical
  let K (S : Finset ℍ) : Submodule ℂ (ModularForm 𝒮ℒ k) := {
    carrier := { f | ∀ z ∈ S, f z = 0 }
    zero_mem' := by simp
    add_mem' := by
      intro f g hf hg z hz
      change f z + g z = 0
      rw [hf z hz, hg z hz, add_zero]
    smul_mem' := by
      intro c f hf z hz
      change c • f z = 0
      rw [hf z hz, smul_zero] }
  obtain ⟨_, ⟨S, rfl⟩, hmin⟩ :=
    wellFounded_lt.has_min (Set.range K) ⟨_, ∅, rfl⟩
  refine ⟨S, fun f hf => ?_⟩
  ext z
  have le : K (insert z S) ≤ K S := fun _ h x hx => h x (Finset.mem_insert_of_mem hx)
  have eq : K (insert z S) = K S :=
    le.eq_or_lt.resolve_right (hmin _ ⟨_, rfl⟩)
  have hf' : f ∈ K (insert z S) := eq.symm ▸ (show f ∈ K S from hf)
  exact hf' z (Finset.mem_insert_self _ _)

/-- The norm takes a cusp form to a level-one modular form, detecting nonvanishing.
Its value at a point vanishes whenever the input does, by the identity coset. -/
theorem cuspFinite (Γ : Subgroup (GL (Fin 2) ℝ)) [Γ.IsArithmetic] [Γ.HasDetOne] (k : ℤ) :
    FiniteDimensional ℂ (CuspForm Γ k) := by
  classical
  obtain ⟨S, hs⟩ := detects (k * Nat.card (𝒮ℒ ⧸ Γ.subgroupOf 𝒮ℒ))
  let ev : CuspForm Γ k →ₗ[ℂ] (↥S → ℂ) := {
    toFun := fun f z => f z.val
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  apply FiniteDimensional.of_injective ev
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro f hf
  suffices h : ModularForm.norm 𝒮ℒ f = 0 by simpa [ModularForm.norm_eq_zero_iff] using h
  apply hs
  intro z hz
  have h : f z = 0 := congrFun hf ⟨z, hz⟩
  simpa [Finset.prod_eq_zero_iff, QuotientGroup.exists_mk] using ⟨1, by simpa using h⟩

/-- The q-expansion image has finite dimension, and its constant terms vanish. -/

theorem finiteCoefficients : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H1_R1.H2 := by
  intro N hN _
  let : NeZero N := ⟨hN.ne'⟩
  let Γ := (CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)
  have : Γ.IsArithmetic := by unfold Γ; infer_instance
  have : Γ.HasDetOne := by unfold Γ; infer_instance
  have := cuspFinite Γ 2
  have hp : (1 : ℝ) ∈ Γ.strictPeriods := by
    change (1 : ℝ) ∈ (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)).strictPeriods
    simp
  let c : CuspForm Γ 2 →ₗ[ℂ] (ℕ → ℂ) := {
    toFun := fun f n => (qExpansion 1 f).coeff n
    map_add' := by
      intro f g
      ext n
      change (qExpansion 1 (⇑f + ⇑g)).coeff n = _
      rw [ModularForm.qExpansion_add one_pos hp f g]
      simp
    map_smul' := by
      intro a f
      ext n
      change (qExpansion 1 (a • ⇑f)).coeff n = _
      rw [ModularForm.qExpansion_smul one_pos hp a f]
      simp }
  refine ⟨LinearMap.range c, inferInstance, ?_, ?_⟩
  · rintro _ ⟨f, rfl⟩
    exact CuspFormClass.qExpansion_coeff_zero f one_pos hp
  · intro a
    simp only [LinearMap.mem_range]
    exact exists_congr fun _ => eq_comm


end
end HasseDimension

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H1_R1.H2 :=
  HasseDimension.finiteCoefficients
