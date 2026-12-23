import OMAStatements.S_mo_224026

open OMA.S_mo_224026

namespace OMA.P_mo_224026
open MeasureTheory

lemma scaled {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (A : Ω → Matrix (Fin n) (Fin n) ℂ)
    (ev : Ω → ℂ) (v : Ω → Fin n → ℂ) (c : Ω → ℂ)
    (hv : ∀ ω, v ω ≠ 0 ∧ (A ω).mulVec (v ω) = ev ω • v ω) (hc : ∀ ω, c ω ≠ 0) :
    ∀ ω, c ω • v ω ≠ 0 ∧ (A ω).mulVec (c ω • v ω) = ev ω • (c ω • v ω) := by
  intro ω
  refine ⟨smul_ne_zero (hc ω) (hv ω).1, ?_⟩
  rw [Matrix.mulVec_smul, (hv ω).2, smul_comm]

end OMA.P_mo_224026

theorem OMA.solution : type_of% @OMA.S_mo_224026.main := by
  intro Ω _ μ n A ev v i hv hev hpos
  have hvi : Measurable (fun ω => v ω i) := (measurable_pi_apply i).comp hv
  have hS : MeasurableSet {ω | v ω i = 0} := hvi (MeasurableSet.singleton 0)
  set c₁ : Ω → ℂ := fun ω => if v ω i = 0 then 1 else (v ω i)⁻¹ with hc₁
  set c₂ : Ω → ℂ := fun ω => if v ω i = 0 then 1 else 2 * (v ω i)⁻¹ with hc₂
  have m₁ : Measurable c₁ := Measurable.ite hS measurable_const hvi.inv
  have m₂ : Measurable c₂ := Measurable.ite hS measurable_const (measurable_const.mul hvi.inv)
  have n₁ : ∀ ω, c₁ ω ≠ 0 := by
    intro ω; by_cases h : v ω i = 0 <;> simp [hc₁, h]
  have n₂ : ∀ ω, c₂ ω ≠ 0 := by
    intro ω; by_cases h : v ω i = 0 <;> simp [hc₂, h]
  refine ⟨fun ω => c₁ ω • v ω, fun ω => c₂ ω • v ω, m₁.smul hv, m₂.smul hv,
    OMA.P_mo_224026.scaled A ev v c₁ hev n₁, OMA.P_mo_224026.scaled A ev v c₂ hev n₂, ?_⟩
  intro heq
  have mu1 : Measurable (fun ω => (c₁ ω • v ω) i) := (measurable_pi_apply i).comp (m₁.smul hv)
  have mu2 : Measurable (fun ω => (c₂ ω • v ω) i) := (measurable_pi_apply i).comp (m₂.smul hv)
  have h := congrArg (fun m : MeasureTheory.Measure ℂ => m {1}) heq
  simp only at h
  rw [MeasureTheory.Measure.map_apply mu1 (MeasurableSet.singleton 1),
    MeasureTheory.Measure.map_apply mu2 (MeasurableSet.singleton 1)] at h
  have e1 : (fun ω => (c₁ ω • v ω) i) ⁻¹' {1} = {ω | v ω i ≠ 0} := by
    ext ω
    by_cases h : v ω i = 0 <;> simp [hc₁, h]
  have e2 : (fun ω => (c₂ ω • v ω) i) ⁻¹' {1} = ∅ := by
    ext ω
    by_cases h : v ω i = 0 <;> norm_num [hc₂, h, mul_assoc]
  rw [e1, e2, MeasureTheory.measure_empty] at h
  exact hpos h
