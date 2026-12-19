import OMAStatements.S_mo_407950
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_407950.main := by
  intro M f hcard
  set S := Finset.univ.filter (fun σ : Fin 4 → Bool =>
      ∀ m : Fin M, ∃ i : Fin 3, σ (f m i).1 = (f m i).2) with hS
  have hcompl : (Sᶜ).card = 1 := by
    rw [Finset.card_compl, hcard]; simp
  obtain ⟨σ, hσ⟩ := Finset.card_eq_one.mp hcompl
  have hσmem : σ ∈ Sᶜ := by rw [hσ]; simp
  have hσn : ¬ ∀ m : Fin M, ∃ i : Fin 3, σ (f m i).1 = (f m i).2 := by
    simpa [hS] using hσmem
  push Not at hσn
  obtain ⟨m, hm⟩ := hσn
  -- a variable not used by clause m
  have hj : ∃ j : Fin 4, ∀ i : Fin 3, (f m i).1 ≠ j := by
    by_contra hcon
    push Not at hcon
    have hsurj : Function.Surjective (fun i : Fin 3 => (f m i).1) := fun j => hcon j
    have := Fintype.card_le_of_surjective _ hsurj
    simp at this
  obtain ⟨j, hj⟩ := hj
  let τ : Fin 4 → Bool := Function.update σ j (!σ j)
  have hτ : τ ∈ Sᶜ := by
    simp only [hS, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and]
    intro hall
    obtain ⟨i, hi⟩ := hall m
    apply hm i
    have : τ (f m i).1 = σ (f m i).1 := Function.update_of_ne (hj i) _ _
    rw [← this]; exact hi
  rw [hσ, Finset.mem_singleton] at hτ
  have := congrFun hτ j
  simp [τ] at this
