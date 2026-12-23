import OMAStatements.S_mo_245214
import Mathlib

namespace W212A
open MeasureTheory

lemma iter_two_mul (m : ℕ) (b : Bool) : Nat.iterate not (2 * m) b = b := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 + 2 * m by ring, Function.iterate_add_apply, ih]
    simp

lemma inv_set (s : Set Bool) (h : not ⁻¹' s = s) : s = ∅ ∨ s = Set.univ := by
  by_cases ht : true ∈ s
  · right
    have hf : false ∈ s := by
      have : true ∈ not ⁻¹' s := by rw [h]; exact ht
      simpa using this
    ext b; cases b <;> simp [ht, hf]
  · left
    have hf : false ∉ s := by
      intro hf
      have : false ∈ not ⁻¹' s := by rw [h]; exact hf
      exact ht (by simpa using this)
    ext b; cases b <;> simp [ht, hf]

noncomputable def P : Measure Bool := (PMF.uniformOfFintype Bool).toMeasure

lemma erg : Ergodic not P := by
  refine ⟨⟨measurable_of_countable _, ?_⟩, ⟨?_⟩⟩
  · ext s hs
    rw [Measure.map_apply (measurable_of_countable _) hs]
    unfold P
    rw [PMF.toMeasure_apply_fintype, PMF.toMeasure_apply_fintype]
    classical
    have key : ∀ t : Set Bool, (∑ x, t.indicator (PMF.uniformOfFintype Bool) x) =
        (if true ∈ t then (2:ENNReal)⁻¹ else 0) + (if false ∈ t then (2:ENNReal)⁻¹ else 0) := by
      intro t
      simp [Set.indicator, PMF.uniformOfFintype_apply]
    rw [key, key]
    simp only [Set.mem_preimage, Bool.not_true, Bool.not_false]
    rw [add_comm]
  · intro s _ hs
    rcases inv_set s hs with h | h
    · subst h; exact Filter.eventuallyConst_pred.mpr (Or.inr (Filter.Eventually.of_forall fun _ => id))
    · subst h; exact Filter.eventuallyConst_pred.mpr (Or.inl (Filter.Eventually.of_forall fun _ => trivial))

end W212A

open MeasureTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_245214.main) := by
  intro h
  have hP : IsProbabilityMeasure W212A.P := by unfold W212A.P; infer_instance
  have hv : ∀ k (ω : Bool), Nat.iterate not (2 * k + 2 + (if ω then 1 else 0)) ω = false := by
    intro k ω
    cases ω
    · simp only [Bool.false_eq_true, if_false, add_zero]
      rw [show 2 * k + 2 = 2 * (k + 1) by ring, W212A.iter_two_mul]
    · simp only [if_true]
      rw [show 2 * k + 2 + 1 = 1 + 2 * (k + 1) by ring, Function.iterate_add_apply,
        W212A.iter_two_mul]
      rfl
  have := @h Bool _ W212A.P hP not Bool _ (fun k ω => Nat.iterate not k ω)
    (fun k ω => 2 * k + 2 + (if ω then 1 else 0)) {true} W212A.erg
    (fun _ => measurable_of_countable _)
    (fun k ω => Function.iterate_succ_apply not k ω)
    (fun _ => measurable_of_countable _)
    (fun k ω => by omega)
    (fun k ω => by split_ifs <;> omega)
    (fun k ω ω' hh => by
      have h1 := hh 1 le_rfl (by split_ifs <;> omega)
      simp only [Function.iterate_one] at h1
      have : ω = ω' := by simpa using h1
      rw [this])
    (measurableSet_singleton _)
    (by
      unfold W212A.P
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
      simp [PMF.uniformOfFintype_apply])
  have he : ∀ k, {ω : Bool | Nat.iterate not (2 * k + 2 + (if ω then 1 else 0)) ω ∈ ({true} : Set Bool)} = ∅ := by
    intro k
    ext ω
    simp [hv k ω]
  simp only [he, measure_empty] at this
  simp at this
