import OMAStatements.S_mo_381633
import Mathlib
-- Credit: @pankajarm
open MeasureTheory ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_mo_381633.main := by
  intro Ω ι mΩ μ _ m hle
  classical
  have part1 : ∀ (k : ℕ) (G : SimpleGraph ι), (∀ i, (G.neighborSet i).encard ≤ k) →
      iIndep m μ → OMA.S_mo_381633.GraphDependent m μ k G := by
    intro k G hdeg hind
    refine ⟨hdeg, fun i => ?_⟩
    have h := indep_iSup_of_disjoint hle hind
      (S := ({i} : Set ι)) (T := {j | j ≠ i ∧ ¬ G.Adj i j})
      (by
        rw [Set.disjoint_singleton_left]
        intro hi
        exact hi.1 rfl)
    rwa [iSup_singleton] at h
  refine ⟨part1, ?_⟩
  constructor
  · rintro ⟨G, hdeg, hind⟩
    have hnadj : ∀ i j, ¬ G.Adj i j := by
      intro i j hij
      have h0 := hdeg i
      simp only [Nat.cast_zero, nonpos_iff_eq_zero, Set.encard_eq_zero] at h0
      have : j ∈ G.neighborSet i := hij
      rw [h0] at this
      exact this
    rw [iIndep_iff]
    intro s
    induction s using Finset.induction_on with
    | empty => intro f _; simp
    | insert a s has ih =>
      intro f hf
      rw [Finset.set_biInter_insert, Finset.prod_insert has]
      have hI := hind a
      rw [Indep_iff] at hI
      rw [hI (f a) (⋂ i ∈ s, f i) (hf a (Finset.mem_insert_self a s))]
      · rw [ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]
      · refine Finset.measurableSet_biInter s (fun i hi => ?_)
        have hmi : m i ≤ ⨆ j ∈ {j | j ≠ a ∧ ¬ G.Adj a j}, m j := by
          refine le_iSup₂ (f := fun j (_ : j ∈ {j | j ≠ a ∧ ¬ G.Adj a j}) => m j) i ?_
          exact ⟨fun h => has (h ▸ hi), hnadj a i⟩
        exact hmi _ (hf i (Finset.mem_insert_of_mem hi))
  · intro hind
    exact ⟨⊥, part1 0 ⊥ (fun i => by simp) hind⟩
