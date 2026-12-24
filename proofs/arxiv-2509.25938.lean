import OMAStatements.S_arxiv_2509_25938
import Mathlib

open OMA.S_arxiv_2509_25938 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2509_25938.main := by
  intro n R _ _ Q₂ _ u C X P hP hPC hk
  classical
  by_contra hcon
  push_neg at hcon
  obtain ⟨a1, ha1X, ha1C⟩ := hcon
  set s := X.support.filter (fun x => x ∉ C) with hs
  have hsne : s.Nonempty := ⟨a1, Finset.mem_filter.mpr ⟨ha1X, ha1C⟩⟩
  have hPne : P.support.Nonempty := Finsupp.support_nonempty_iff.mpr hP
  set a0 := s.max' hsne with ha0
  set b0 := P.support.max' hPne with hb0
  have ha0s : a0 ∈ s := Finset.max'_mem _ _
  have hb0P : b0 ∈ P.support := Finset.max'_mem _ _
  obtain ⟨ha0X, ha0C⟩ := Finset.mem_filter.mp ha0s
  have hb0C : b0 ∈ C := hPC b0 hb0P
  have hkC : a0 + b0 ∉ C := by
    intro h
    apply ha0C
    have := C.sub_mem h hb0C
    simpa using this
  apply hkC
  apply hk
  unfold productCoeff
  rw [Finset.sum_eq_single a0]
  · rw [add_sub_cancel_left]
    refine mul_ne_zero (mul_ne_zero ?_ ?_) (Units.ne_zero _)
    · exact Finsupp.mem_support_iff.mp ha0X
    · exact Finsupp.mem_support_iff.mp hb0P
  · intro a haX hne
    by_cases hPa : P (a0 + b0 - a) = 0
    · rw [hPa]; simp
    · exfalso
      have hbP : a0 + b0 - a ∈ P.support := Finsupp.mem_support_iff.mpr hPa
      have hbC : a0 + b0 - a ∈ C := hPC _ hbP
      have hble : a0 + b0 - a ≤ b0 := Finset.le_max' _ _ hbP
      have haC : a ∉ C := by
        intro h
        apply ha0C
        have h2 := C.sub_mem (C.add_mem h hbC) hb0C
        have : a + (a0 + b0 - a) - b0 = a0 := by abel
        rw [this] at h2
        exact h2
      have has : a ∈ s := Finset.mem_filter.mpr ⟨haX, haC⟩
      have hale : a ≤ a0 := Finset.le_max' _ _ has
      have hge : a0 ≤ a := by
        have h3 := sub_le_sub_left hble (a0 + b0)
        have e1 : a0 + b0 - (a0 + b0 - a) = a := by abel
        have e2 : a0 + b0 - b0 = a0 := by abel
        rw [e1, e2] at h3
        exact h3
      exact hne (le_antisymm hale hge)
  · intro h
    exact absurd ha0X h
