import OMAStatements.S_mo_253849
import Mathlib.Tactic.Linarith
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric

open Filter MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_253849.main := by
  intro Ω _ P _ m D hm hsmall hq
  constructor
  · intro ε hε
    filter_upwards [hsmall ε hε, hq] with n ha hb
    let H := fun k ω => if |D n k ω| ≤ ε then D n k ω else 0
    refine ⟨H, fun k => (hm n k).ite (measurableSet_le (continuous_abs.measurable.comp (hm n k)) measurable_const)
      measurable_const, ?_, ?_⟩
    · intro k ω
      unfold H
      split
      · assumption
      · simpa using hε.le
    let A := {ω | ∃ k < m n, ε < |D n k ω|}
    let B := {ω | (∑ k ∈ Finset.range (m n), D n k ω ^ 2) ≤ 1 / 2}
    let C := {ω | 1 / 2 < ∑ k ∈ Finset.range (m n), H k ω * D n k ω}
    have cover : (univ : Set Ω) ⊆ (A ∪ B) ∪ C := by
      intro ω _
      by_cases h : ω ∈ A ∪ B
      · exact Or.inl h
      right
      have he : (∑ k ∈ Finset.range (m n), H k ω * D n k ω) =
          ∑ k ∈ Finset.range (m n), D n k ω ^ 2 := by
        apply Finset.sum_congr rfl
        intro k hk
        have hle : |D n k ω| ≤ ε := le_of_not_gt fun hgt =>
          h (Or.inl ⟨k,Finset.mem_range.mp hk,hgt⟩)
        simp [H,hle,sq]
      change 1 / 2 < ∑ k ∈ Finset.range (m n), H k ω * D n k ω
      rw [he]
      exact lt_of_not_ge fun hle => h (Or.inr hle)
    have ht := (measureReal_mono (μ := P) cover).trans (measureReal_union_le _ _)
    rw [probReal_univ] at ht
    change P.real A < 1 / 4 at ha
    change P.real B < 1 / 4 at hb
    change 1 / 2 ≤ P.real C
    linarith [measureReal_union_le (μ := P) A B]
  · intro τ ht hi
    let f := fun t ω => if t ≤ τ ω then (1 : ℝ) else 0
    have order (s t : ℝ) (hs : s ∈ range τ) (he : f s = f t) : t ≤ s := by
      obtain ⟨ω,rfl⟩ := hs
      by_contra! h
      simpa [f,not_le.mpr h] using congrFun he ω
    have hin : InjOn f (range τ) := fun s hs t ht' h =>
      le_antisymm (order t s ht' h.symm) (order s t hs h)
    intro hf
    apply hi
    refine Finite.of_finite_image (hf.subset (image_mono ?_)) hin
    rintro _ ⟨ω,rfl⟩
    exact ht ω
