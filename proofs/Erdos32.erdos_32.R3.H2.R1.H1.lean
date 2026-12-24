import OMAReductions.R_Erdos32_erdos_32_R3_H2_R1

open Filter

theorem OMA.solution : OMA.R_Erdos32_erdos_32_R3_H2_R1.H1 := by
  intro S
  let u := Ultrafilter.of (atTop : Filter ℕ)
  let A : Set ℕ := {a | ∀ᶠ m in u, a ∈ S m}
  refine ⟨A, fun N => ?_⟩
  have agree (a : ℕ) : ∀ᶠ m in u, a ∈ A ↔ a ∈ S m := by
    by_cases h : a ∈ A
    · simpa only [h, true_iff] using (show ∀ᶠ m in u, a ∈ S m from h)
    · simp only [h, false_iff]
      exact Ultrafilter.eventually_not.mpr h
  have late : ∀ᶠ m in u, N ≤ m :=
    (eventually_ge_atTop N).filter_mono (Ultrafilter.of_le _)
  exact (late.and ((Set.finite_Iic N).eventually_all.mpr fun a _ => agree a)).exists
