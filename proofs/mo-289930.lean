import OMAStatements.S_mo_289930
import Mathlib

/-! Formalization of the two-atom counterexample described in the statement.
All four subsets have different masses. Consequently a measurable real
function on this space is uniquely determined by its law. -/

open MeasureTheory Set
open scoped ENNReal

private noncomputable def coin : Measure Bool :=
  ENNReal.ofReal (1/3) • Measure.dirac false + ENNReal.ofReal (2/3) • Measure.dirac true

private theorem mass (s : Set Bool) [DecidablePred (· ∈ s)] :
    coin s = ENNReal.ofReal ((if false ∈ s then 1/3 else 0) + (if true ∈ s then 2/3 else 0)) := by
  rw [coin, Measure.add_apply, Measure.smul_apply, Measure.smul_apply, Measure.dirac_apply,
    Measure.dirac_apply]
  by_cases hf : false ∈ s <;> by_cases ht : true ∈ s <;>
    norm_num [Set.indicator, hf, ht, smul_eq_mul]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

private theorem mass_injective {s t : Set Bool} (h : coin s = coin t) : s = t := by
  classical
  rw [mass, mass] at h
  have eqn := congrArg ENNReal.toReal h
  by_cases sf : false ∈ s <;> by_cases st : true ∈ s <;>
    by_cases tf : false ∈ t <;> by_cases tt : true ∈ t <;>
    norm_num [sf,st,tf,tt,ENNReal.toReal_ofReal] at eqn <;>
    (ext b; cases b <;> simp_all)

private theorem law_injective (f g : Bool → ℝ) (h : coin.map f = coin.map g) : f = g := by
  have mf : Measurable f := measurable_of_countable _
  have mg : Measurable g := measurable_of_countable _
  funext b
  have eqn := congrArg (fun m : Measure ℝ => m {f b}) h
  change coin.map f {f b} = coin.map g {f b} at eqn
  rw [Measure.map_apply mf (measurableSet_singleton _), Measure.map_apply mg (measurableSet_singleton _)] at eqn
  have same := mass_injective eqn
  have mem : b ∈ f ⁻¹' {f b} := rfl
  exact (same ▸ mem : b ∈ g ⁻¹' {f b}).symm

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_289930.main) := by
  classical
  intro statement
  let _ : IsProbabilityMeasure coin := ⟨by rw [mass]; norm_num⟩
  let X (b : Bool) : ℝ := if b then 1 else 2
  let Y (b : Bool) : ℝ := if b then 2 else 1
  have dominates (x : ℝ) : coin {b | x < X b} ≤ coin {b | x < Y b} := by
    rw [mass,mass]
    apply ENNReal.ofReal_le_ofReal
    by_cases h : x < 1 <;> by_cases k : x < 2 <;> norm_num [X,Y,h,k]
    linarith
  obtain ⟨N,hN,X',Y',Z,_,_,_,hX,hY,order⟩ := statement Bool coin X Y
    (measurable_of_countable _) (measurable_of_countable _)
    (fun b => by cases b <;> norm_num [X]) (fun b => by cases b <;> norm_num [Y]) dominates
  have empty : N = ∅ := mass_injective (by simpa using hN)
  have point := order false (by simp [empty])
  rw [law_injective _ _ hX,law_injective _ _ hY] at point
  norm_num [X,Y] at point
  linarith [point.1,point.2]
