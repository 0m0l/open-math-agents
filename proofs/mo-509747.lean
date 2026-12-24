import OMAStatements.S_mo_509747
import Mathlib

namespace OMA.P509747

/-- Two points for `t ≠ 1`, one point at `t = 1`. -/
abbrev M (t : unitInterval) : Type := {b : Bool // b = true ∨ t ≠ 1}

/-- The chart around the point `b` (empty at time 1 for `b = false`). -/
noncomputable def chart (t : unitInterval) (b : Bool) :
    OpenPartialHomeomorph (M t) (Fin 0 → ℝ) where
  toFun := fun _ => 0
  invFun := fun _ => if h : b = true ∨ t ≠ 1 then ⟨b, h⟩ else ⟨true, Or.inl rfl⟩
  source := {x | x.1 = b}
  target := {_y | b = true ∨ t ≠ 1}
  map_source' := by
    rintro ⟨x, hx⟩ h
    simp only [Set.mem_ofPred_eq] at h
    subst h
    exact hx
  map_target' := by
    intro y h
    simp only [Set.mem_ofPred_eq] at h
    simp [dif_pos h]
  left_inv' := by
    rintro ⟨x, hx⟩ h
    simp only [Set.mem_ofPred_eq] at h
    subst h
    simp [dif_pos hx]
  right_inv' := by
    intro y _
    exact Subsingleton.elim _ _
  open_source := isOpen_discrete _
  open_target := isOpen_const
  continuousOn_toFun := continuousOn_const
  continuousOn_invFun := continuousOn_const

end OMA.P509747

open OMA.P509747 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_509747.main) := by
  intro h
  have key := h 0 M Bool chart ?_ ?_
  · obtain ⟨e⟩ := key
    have h01 : (0 : unitInterval) ≠ 1 := zero_ne_one
    have hsub : ∀ x y : M 1, x = y := by
      rintro ⟨x, hx⟩ ⟨y, hy⟩
      have hx' : x = true := by simpa using hx
      have hy' : y = true := by simpa using hy
      subst hx' hy'
      rfl
    have := e.injective (hsub (e ⟨true, Or.inl rfl⟩) (e ⟨false, Or.inr h01⟩))
    simp at this
  · rintro t ⟨x, hx⟩
    exact ⟨x, rfl⟩
  · intro i j
    dsimp only
    have hS : {q : (Fin 0 → ℝ) × unitInterval | q.1 ∈ (chart q.2 j).target ∧
        (chart q.2 j).symm q.1 ∈ (chart q.2 i).source} =
        {q | (j = true ∨ q.2 ≠ 1) ∧ j = i} := by
      ext q
      simp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨h1, ?_⟩
        have h1' : j = true ∨ q.2 ≠ 1 := h1
        have h2' : (if h : j = true ∨ q.2 ≠ 1 then (⟨j, h⟩ : M q.2)
            else ⟨true, Or.inl rfl⟩).1 = i := h2
        rw [dif_pos h1'] at h2'
        exact h2'
      · rintro ⟨h1, h2⟩
        refine ⟨h1, ?_⟩
        show (if h : j = true ∨ q.2 ≠ 1 then (⟨j, h⟩ : M q.2)
            else ⟨true, Or.inl rfl⟩).1 = i
        rw [dif_pos h1]
        exact h2
    rw [hS]
    refine ⟨?_, ?_⟩
    · have ho : IsOpen {q : (Fin 0 → ℝ) × unitInterval | q.2 ≠ 1} :=
        (isOpen_compl_singleton (x := (1 : unitInterval))).preimage continuous_snd
      cases i <;> cases j
      · simpa using ho
      · simp
      · simp
      · simp
    · apply Continuous.continuousOn
      exact Continuous.prodMk
        (continuous_of_const (fun _ _ => Subsingleton.elim _ _)) continuous_snd
